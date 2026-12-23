import AbelianRankT0
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# More `T = 0` abelian spectra

* `realizable_iff`: a `U(1)^r`, `T = 0` spectrum exists if and only if `r ≤ 17`.
* `anomalyFree_qB`: a second `U(1)^17` spectrum with 290 charged hypermultiplets, whose sign vectors
  are an all-ones column followed by the 16 columns of the Nordstrom-Robinson code.
* `not_equivalent`: the two `U(1)^17` spectra are not related by a rational change of basis of the
  charges, a permutation of the hypermultiplets and sign flips of single hypermultiplets.
-/

open Finset

namespace SixD

/-! ## Every rank up to 17 -/

/-- the vectors `4 e_1, ..., 4 e_r` -/
def Er (r : ℕ) : Fin r → Fin r → ℤ := fun I i => if I = i then 4 else 0

/-- the sign vectors of the first spectrum, restricted to the first `r` charges -/
def Sr {r : ℕ} (hr : r ≤ 17) : Fin 256 → Fin r → ℤ := fun m i => S m (Fin.castLE hr i)

def qr {r : ℕ} (hr : r ≤ 17) : Fin (r + r + 256) → Fin r → ℤ :=
  Fin.append (Fin.append (Er r) (Er r)) (Sr hr)

def br (r : ℕ) : Fin r → Fin r → ℤ := fun i j => if i = j then 16 else 0

lemma split_append {r k : ℕ} (E : Fin r → Fin r → ℤ) (T : Fin k → Fin r → ℤ)
    (f : (Fin r → ℤ) → ℤ) :
    ∑ I, f (Fin.append (Fin.append E E) T I) = ∑ I, f (E I) + ∑ I, f (E I) + ∑ m, f (T m) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma Er_sum2 {r : ℕ} (i j : Fin r) : ∑ I, Er r I i * Er r I j = if i = j then 16 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases a : i = j
    · subst a; simp [Er]
    · simp [Er, a]
  · intro I _ hI; simp [Er, hI]
  · simp

lemma Er_sum4 {r : ℕ} (i j k l : Fin r) : ∑ I, Er r I i * Er r I j * Er r I k * Er r I l
    = if i = j ∧ i = k ∧ i = l then 256 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases a : i = j
    · subst a
      by_cases b : i = k
      · subst b
        by_cases c : i = l
        · subst c; simp [Er]
        · simp [Er, c]
      · simp [Er, b]
    · simp [Er, a]
  · intro I _ hI; simp [Er, hI]
  · simp

/-- second moments of the sign vectors of the first spectrum -/
lemma S_sum2 (i j : Fin 17) : ∑ m, S m i * S m j = if i = j then 256 else 0 := by
  have h1 := grav17 i j
  rw [split (fun v => v i * v j)] at h1
  have h2 : ∑ I, E4 I i * E4 I j = if i = j then 16 else 0 := Er_sum2 i j
  rw [h2] at h1
  unfold b17 at h1
  split_ifs at h1 ⊢ <;> linarith

/-- fourth moments of the sign vectors of the first spectrum -/
lemma S_sum4 (i j k l : Fin 17) : ∑ m, S m i * S m j * S m k * S m l
    = b17 i j * b17 k l + b17 i k * b17 j l + b17 i l * b17 j k
      - 2 * (if i = j ∧ i = k ∧ i = l then 256 else 0) := by
  have h1 := gauge17 i j k l
  rw [split (fun v => v i * v j * v k * v l), E4sum] at h1
  linarith

lemma br_cast {r : ℕ} (hr : r ≤ 17) (i j : Fin r) :
    b17 (Fin.castLE hr i) (Fin.castLE hr j) = br r i j := by
  simp [b17, br, Fin.ext_iff]

lemma anomalyFree_qr {r : ℕ} (hr : r ≤ 17) : AnomalyFree r (r + r + 256) (qr hr) (br r) where
  grav i j := by
    unfold qr
    rw [split_append _ _ (fun v => v i * v j), Er_sum2]
    have := S_sum2 (Fin.castLE hr i) (Fin.castLE hr j)
    simp only [Sr, this, br, Fin.ext_iff, Fin.val_castLE]
    split_ifs <;> norm_num
  gauge i j k l := by
    unfold qr
    rw [split_append _ _ (fun v => v i * v j * v k * v l), Er_sum4]
    have := S_sum4 (Fin.castLE hr i) (Fin.castLE hr j) (Fin.castLE hr k) (Fin.castLE hr l)
    simp only [Sr, this, br_cast]
    simp only [Fin.ext_iff, Fin.val_castLE]
    ring

lemma posDef_br (r : ℕ) : PosDef (br r) := by
  intro x hx
  have e1 : B (br r) x x = ∑ i, 16 * (x i) ^ 2 := by
    rw [B]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [br]; ring
    · intro j _ hj; simp [br, Ne.symm hj]
    · simp
  rw [e1]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩

/-- **All ranks.** A `U(1)^r`, `T = 0` spectrum exists if and only if `r ≤ 17`. -/
theorem realizable_iff (r : ℕ) : Realizable r ↔ r ≤ 17 :=
  ⟨fun h => max_abelian_rank_T0.2 h,
   fun hr => ⟨r + r + 256, qr hr, br r, anomalyFree_qr hr, posDef_br r, by omega⟩⟩

/-! ## The second rank-17 spectrum -/

/-- linear part: the 17 coordinates as elements of `F_2^5` -/
def u : Fin 17 → ℕ := ![0, 11, 19, 13, 21, 31, 7, 14, 22, 25, 1, 26, 2, 28, 4, 8, 16]

/-- the eight coset representatives, as 17-bit words -/
def rep : Fin 8 → ℕ := ![0, 946, 2236, 2920, 8494, 8932, 10354, 11230]

def R (c : Fin 8) (i : Fin 17) : ℤ := if (rep c).testBit i then -1 else 1

def SB2 (p : Fin 8 × Fin 32) (i : Fin 17) : ℤ := sgn p.2 (u i) * R p.1 i

/-- the 256 sign vectors of the second spectrum -/
def SB : Fin 256 → Fin 17 → ℤ :=
  fun m => SB2 ((finProdFinEquiv (m := 8) (n := 32)).symm m)

/-- 17 + 17 + 256 = 290 charge vectors of the second `U(1)^17` spectrum -/
def qB : Fin (17 + 17 + 256) → Fin 17 → ℤ := Fin.append (Fin.append E4 E4) SB

lemma sum_SB (f : (Fin 17 → ℤ) → ℤ) : ∑ m, f (SB m) = ∑ c, ∑ k, f (SB2 (c, k)) := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (finProdFinEquiv (m := 8) (n := 32)).symm (fun p => f (SB2 p))

def sumL32 (v : ℕ) : ℤ := (List.range 32).foldl (fun s m => s + sgnL m v) 0

lemma sum_sgn32_aux : ∀ v < 32, sumL32 v = if v = 0 then 32 else 0 := by decide +kernel

lemma sum_sgn32 (v : ℕ) (hv : v < 32) : ∑ k : Fin 32, sgn k v = if v = 0 then 32 else 0 := by
  rw [← sum_sgn32_aux v hv, sumL32, foldl_eq (fun m => sgnL m v) 32]
  exact Finset.sum_congr rfl fun m _ => sgn_eq m v

lemma codeB2 : ∀ i j : Fin 17, (u i ^^^ u j) < 32 ∧
    (∑ I, E4 I i * E4 I j) + (∑ I, E4 I i * E4 I j)
      + (∑ c, R c i * R c j) * (if u i ^^^ u j = 0 then 32 else 0) = 18 * b17 i j := by
  decide +kernel

lemma codeB4 : ∀ i j k l : Fin 17, (u i ^^^ u j ^^^ u k ^^^ u l) < 32 ∧
    (if i = j ∧ i = k ∧ i = l then (256:ℤ) else 0) + (if i = j ∧ i = k ∧ i = l then 256 else 0)
      + (if u i ^^^ u j ^^^ u k ^^^ u l = 0 then (∑ c, R c i * R c j * R c k * R c l) * 32 else 0)
      = b17 i j * b17 k l + b17 i k * b17 j l + b17 i l * b17 j k := by decide +kernel

theorem anomalyFree_qB : AnomalyFree 17 (17 + 17 + 256) qB b17 where
  grav i j := by
    unfold qB
    rw [split_append _ _ (fun v => v i * v j), sum_SB (fun v => v i * v j), ← (codeB2 i j).2,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_sgn32 _ (codeB2 i j).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sgn_mul]; simp only [SB2]; ring
  gauge i j k l := by
    unfold qB
    rw [split_append _ _ (fun v => v i * v j * v k * v l), E4sum,
      sum_SB (fun v => v i * v j * v k * v l), ← (codeB4 i j k l).2]
    congr 1
    have e : ∀ c, ∑ m : Fin 32, SB2 (c, m) i * SB2 (c, m) j * SB2 (c, m) k * SB2 (c, m) l
        = R c i * R c j * R c k * R c l * (if u i ^^^ u j ^^^ u k ^^^ u l = 0 then 32 else 0) := by
      intro c
      rw [← sum_sgn32 _ (codeB4 i j k l).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← sgn_mul, ← sgn_mul, ← sgn_mul]; simp only [SB2]; ring
    simp only [e, ← Finset.sum_mul]
    split_ifs <;> simp

/-! ## The two spectra are not equivalent -/

/-- Two spectra of `n` charge vectors are equivalent if they are related by an invertible rational
change of basis `g` of the `r` charges, a permutation `σ` of the hypermultiplets, and a sign flip
`ε I` of each hypermultiplet. Integral changes of basis are a special case. -/
def Equivalent {n r : ℕ} (q q' : Fin n → Fin r → ℤ) : Prop :=
  ∃ (g : Matrix (Fin r) (Fin r) ℚ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℚ),
    IsUnit g.det ∧ (∀ I, ε I = 1 ∨ ε I = -1) ∧
    ∀ I i, (q' (σ I) i : ℚ) = ε I * ∑ j, g i j * (q I j : ℚ)

/-- sanity check: every spectrum is equivalent to itself -/
lemma Equivalent.refl {n r : ℕ} (q : Fin n → Fin r → ℤ) : Equivalent q q :=
  ⟨1, 1, fun _ => 1, by simp, fun _ => Or.inl rfl, fun I i => by simp [Matrix.one_apply]⟩

def dp {r : ℕ} (v w : Fin r → ℤ) : ℤ := ∑ i, v i * w i

/-- If two spectra have the same `b = 16`, an equivalence preserves inner products up to sign. -/
lemma dp_of_equivalent {n : ℕ} {q q' : Fin n → Fin 17 → ℤ}
    (h : AnomalyFree 17 n q b17) (h' : AnomalyFree 17 n q' b17) (he : Equivalent q q') :
    ∃ σ : Equiv.Perm (Fin n), ∀ I J,
      dp (q' (σ I)) (q' (σ J)) = dp (q I) (q J) ∨ dp (q' (σ I)) (q' (σ J)) = -dp (q I) (q J) := by
  obtain ⟨g, σ, ε, -, hε, hq⟩ := he
  refine ⟨σ, ?_⟩
  have hs : ∀ I, ε I * ε I = 1 := by intro I; rcases hε I with h | h <;> rw [h] <;> norm_num
  have G : ∀ {p : Fin n → Fin 17 → ℤ}, AnomalyFree 17 n p b17 →
      ∀ i j, ∑ I, (p I i : ℚ) * p I j = if i = j then 288 else 0 := by
    intro p hp i j
    have := hp.grav i j
    have h2 : ∑ I, (p I i : ℚ) * p I j = 18 * (b17 i j : ℚ) := by exact_mod_cast this
    rw [h2, b17]; split_ifs <;> norm_num
  have ggt : g * g.transpose = 1 := by
    ext i j
    have e1 : ∑ I, (q' (σ I) i : ℚ) * q' (σ I) j = if i = j then 288 else 0 := by
      rw [← G h' i j]; exact Equiv.sum_comp σ (fun I => (q' I i : ℚ) * q' I j)
    have e2 : ∑ I, (q' (σ I) i : ℚ) * q' (σ I) j = 288 * ∑ a, g i a * g j a := by
      calc ∑ I, (q' (σ I) i : ℚ) * q' (σ I) j
          = ∑ I, ∑ a, ∑ b, g i a * g j b * ((q I a : ℚ) * q I b) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [hq, hq]
            have : ε I * (∑ a, g i a * (q I a : ℚ)) * (ε I * ∑ b, g j b * (q I b : ℚ))
                = (ε I * ε I) * ((∑ a, g i a * (q I a : ℚ)) * ∑ b, g j b * (q I b : ℚ)) := by ring
            rw [this, hs, one_mul, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a, ∑ b, g i a * g j b * ∑ I, (q I a : ℚ) * q I b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
        _ = _ := by
            simp only [G h]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp; ring
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    have e3 := e2.symm.trans e1
    split_ifs at e3 ⊢ <;> linarith
  have gtg : g.transpose * g = 1 := mul_eq_one_comm.mp ggt
  intro I J
  have key : (dp (q' (σ I)) (q' (σ J)) : ℚ) = ε I * ε J * dp (q I) (q J) := by
    simp only [dp, Int.cast_sum, Int.cast_mul, hq]
    calc ∑ i, ε I * (∑ a, g i a * (q I a : ℚ)) * (ε J * ∑ b, g i b * (q J b : ℚ))
        = ε I * ε J * ∑ i, ∑ a, ∑ b, (g i a * g i b) * ((q I a : ℚ) * q J b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : ε I * (∑ a, g i a * (q I a : ℚ)) * (ε J * ∑ b, g i b * (q J b : ℚ))
              = ε I * ε J * ((∑ a, g i a * (q I a : ℚ)) * ∑ b, g i b * (q J b : ℚ)) := by ring
          rw [this, Finset.sum_mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ε I * ε J * ∑ a, ∑ b, (∑ i, g i a * g i b) * ((q I a : ℚ) * q J b) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      _ = _ := by
          have o : ∀ a b, ∑ i, g i a * g i b = if a = b then 1 else 0 := by
            intro a b
            have := congrFun (congrFun gtg a) b
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          simp only [o]; simp
  rcases hε I with h1 | h1 <;> rcases hε J with h2 | h2 <;> rw [h1, h2] at key
  · left; exact_mod_cast (by linarith : (dp (q' (σ I)) (q' (σ J)) : ℚ) = dp (q I) (q J))
  · right; exact_mod_cast (by linarith : (dp (q' (σ I)) (q' (σ J)) : ℚ) = -dp (q I) (q J))
  · right; exact_mod_cast (by linarith : (dp (q' (σ I)) (q' (σ J)) : ℚ) = -dp (q I) (q J))
  · left; exact_mod_cast (by linarith : (dp (q' (σ I)) (q' (σ J)) : ℚ) = dp (q I) (q J))

lemma sgn_mul_left (m m' v : ℕ) : sgn m v * sgn m' v = sgn (m ^^^ m') v := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Nat.testBit_xor]
  cases m.testBit t <;> cases m'.testBit t <;> cases v.testBit t <;> simp

lemma dpS_aux : ∀ x < 256, (∑ i, sgnL x (h i)) ≠ 15 ∧ (∑ i, sgnL x (h i)) ≠ -15 := by
  decide +kernel

lemma dp_E4 (I : Fin 17) (v : Fin 17 → ℤ) : dp (E4 I) v = 4 * v I := by
  simp [dp, E4]

lemma dp_comm {r : ℕ} (v w : Fin r → ℤ) : dp v w = dp w v :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- no two charge vectors of the first spectrum have inner product `15` or `-15` -/
lemma dp_q17 (I J : Fin (17 + 17 + 256)) : dp (q17 I) (q17 J) ≠ 15 ∧ dp (q17 I) (q17 J) ≠ -15 := by
  have hSS : ∀ m m' : Fin 256, dp (S m) (S m') ≠ 15 ∧ dp (S m) (S m') ≠ -15 := by
    intro m m'
    have e : dp (S m) (S m') = ∑ i, sgnL ((m : ℕ) ^^^ m') (h i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sgn_eq, ← sgn_mul_left]; rfl
    rw [e]
    exact dpS_aux _ (Nat.xor_lt_two_pow (n := 8) m.2 m'.2)
  have hES : ∀ (K : Fin 17) (v : Fin 17 → ℤ), dp (E4 K) v ≠ 15 ∧ dp (E4 K) v ≠ -15 := by
    intro K v; rw [dp_E4]; constructor <;> omega
  have hq : ∀ K, (∃ i, q17 K = E4 i) ∨ ∃ m, q17 K = S m := by
    intro K
    unfold q17
    induction K using Fin.addCases with
    | left K =>
      rw [Fin.append_left]
      induction K using Fin.addCases with
      | left K => rw [Fin.append_left]; exact Or.inl ⟨K, rfl⟩
      | right K => rw [Fin.append_right]; exact Or.inl ⟨K, rfl⟩
    | right K => rw [Fin.append_right]; exact Or.inr ⟨K, rfl⟩
  rcases hq I with ⟨i, hi⟩ | ⟨m, hm⟩
  · rw [hi]; exact hES _ _
  · rcases hq J with ⟨j, hj⟩ | ⟨m', hm'⟩
    · rw [hj, dp_comm]; exact hES _ _
    · rw [hm, hm']; exact hSS _ _

/-- two charge vectors of the second spectrum have inner product `15` or `-15` -/
lemma dp_qB : ∃ I J, dp (qB I) (qB J) = 15 ∨ dp (qB I) (qB J) = -15 := by
  have : ∃ k : Fin 32, dp (SB2 (0, 0)) (SB2 (0, k)) = -15 := by decide +kernel
  obtain ⟨k, hk⟩ := this
  refine ⟨Fin.natAdd (17 + 17) (finProdFinEquiv (m := 8) (n := 32) (0, 0)),
    Fin.natAdd (17 + 17) (finProdFinEquiv (m := 8) (n := 32) (0, k)), Or.inr ?_⟩
  have e : ∀ p, qB (Fin.natAdd (17 + 17) (finProdFinEquiv (m := 8) (n := 32) p)) = SB2 p := by
    intro p
    unfold qB
    refine (Fin.append_right _ _ _).trans ?_
    unfold SB
    exact congrArg SB2 (Equiv.symm_apply_apply _ p)
  rw [e, e, hk]

/-- **The rank-17 spectrum is not unique.** `q17` and `qB` both solve the anomaly equations with
290 charged hypermultiplets, and they are not equivalent. -/
theorem not_equivalent : ¬ Equivalent q17 qB := by
  intro he
  obtain ⟨σ, hσ⟩ := dp_of_equivalent ⟨grav17, gauge17⟩ anomalyFree_qB he
  obtain ⟨I, J, hIJ⟩ := dp_qB
  have h1 := hσ (σ.symm I) (σ.symm J)
  simp only [Equiv.apply_symm_apply] at h1
  have h2 := dp_q17 (σ.symm I) (σ.symm J)
  omega

end SixD

#print axioms SixD.realizable_iff
#print axioms SixD.anomalyFree_qB
#print axioms SixD.not_equivalent
