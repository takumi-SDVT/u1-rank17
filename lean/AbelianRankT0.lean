import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The maximal rank of a purely abelian gauge group in 6D (1,0) supergravity with T = 0

Anomaly cancellation alone allows `U(1)^r` with positive kinetic matrix exactly up to `r = 17`.
-/

open Finset

namespace SixD
/-! ## Upper bound -/


/-- `T = 0`, gauge group `U(1)^r`, `n` charged hypermultiplets with integer charges `q I i`.
`b` is the anomaly matrix.  Mixed gravitational and pure gauge anomaly equations. -/
structure AnomalyFree (r n : ℕ) (q : Fin n → Fin r → ℤ) (b : Fin r → Fin r → ℤ) : Prop where
  grav : ∀ i j, ∑ I, q I i * q I j = 18 * b i j
  gauge : ∀ i j k l, ∑ I, q I i * q I j * q I k * q I l
      = b i j * b k l + b i k * b j l + b i l * b j k

variable {r n : ℕ}

def dot (x : Fin r → ℚ) (q : Fin r → ℤ) : ℚ := ∑ i, x i * (q i : ℚ)
def B (b : Fin r → Fin r → ℤ) (x y : Fin r → ℚ) : ℚ := ∑ i, ∑ j, x i * y j * (b i j : ℚ)

lemma L2 {q : Fin n → Fin r → ℤ} {b} (h : AnomalyFree r n q b) (x y : Fin r → ℚ) :
    ∑ I, dot x (q I) * dot y (q I) = 18 * B b x y := by
  have h2 : ∀ i j, ∑ I, (q I i : ℚ) * q I j = 18 * b i j := by
    intro i j; exact_mod_cast h.grav i j
  simp only [dot, B, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := h2 i j
  calc ∑ I, x i * (q I i : ℚ) * (y j * q I j) = x i * y j * ∑ I, (q I i : ℚ) * q I j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by ring
    _ = _ := by rw [this]; ring

lemma L4 {q : Fin n → Fin r → ℤ} {b} (h : AnomalyFree r n q b) (x y z w : Fin r → ℚ) :
    ∑ I, dot x (q I) * dot y (q I) * (dot z (q I) * dot w (q I))
      = B b x y * B b z w + B b x z * B b y w + B b x w * B b y z := by
  have h4 : ∀ i j k l, ∑ I, (q I i : ℚ) * q I j * q I k * q I l
      = b i j * b k l + b i k * b j l + b i l * b j k := by
    intro i j k l; exact_mod_cast h.gauge i j k l
  have lhs : ∑ I, dot x (q I) * dot y (q I) * (dot z (q I) * dot w (q I))
      = ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * w l *
          ((b i j : ℚ) * b k l + b i k * b j l + b i l * b j k) := by
    have e : ∀ I, dot x (q I) * dot y (q I) * (dot z (q I) * dot w (q I))
        = ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * w l * ((q I i : ℚ) * q I j * q I k * q I l) := by
      intro I
      simp only [dot, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, h4]
  rw [lhs]
  have t1 : B b x y * B b z w = ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * w l * ((b i j : ℚ) * b k l) := by
    simp only [B]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have t2 : B b x z * B b y w = ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * w l * ((b i k : ℚ) * b j l) := by
    simp only [B]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have t3 : B b x w * B b y z = ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * w l * ((b i l : ℚ) * b j k) := by
    simp only [B]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [t1, t2, t3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

def e (i : Fin r) : Fin r → ℚ := fun j => if j = i then 1 else 0

lemma dot_e (i : Fin r) (q : Fin r → ℤ) : dot (e i) q = q i := by
  simp [dot, e]

lemma B_e_left (b : Fin r → Fin r → ℤ) (i) (y : Fin r → ℚ) : B b (e i) y = ∑ j, y j * b i j := by
  simp only [B, e]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- inverse of the anomaly matrix, supplied as data -/
structure IsInv (b : Fin r → Fin r → ℤ) (c : Fin r → Fin r → ℚ) : Prop where
  symm : ∀ i j, c i j = c j i
  inv : ∀ i k, ∑ j, c k j * (b i j : ℚ) = if i = k then 1 else 0

variable {q : Fin n → Fin r → ℤ} {b : Fin r → Fin r → ℤ} {c : Fin r → Fin r → ℚ}

/-- norm of the charge vector in the inverse metric -/
def a (c : Fin r → Fin r → ℚ) (v : Fin r → ℤ) : ℚ := ∑ i, dot (e i) v * dot (c i) v

lemma Bec (hc : IsInv b c) (i k) : B b (e i) (c k) = if i = k then 1 else 0 := by
  rw [B_e_left]; exact hc.inv i k

lemma Bsymm (hb : ∀ i j, b i j = b j i) (x y : Fin r → ℚ) : B b x y = B b y x := by
  simp only [B]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hb]; ring

lemma sum_a (h : AnomalyFree r n q b) (hc : IsInv b c) : ∑ I, a c (q I) = 18 * r := by
  simp only [a]; rw [Finset.sum_comm]
  simp only [L2 h, Bec hc]; simp [mul_comm]

lemma sum_a_sq (h : AnomalyFree r n q b) (hc : IsInv b c) (hb : ∀ i j, b i j = b j i) :
    ∑ I, a c (q I) ^ 2 = r * (r + 2) := by
  have e1 : ∀ I, a c (q I) ^ 2 = ∑ i, ∑ k, dot (e i) (q I) * dot (c i) (q I) *
      (dot (e k) (q I) * dot (c k) (q I)) := by
    intro I; rw [sq, a, Finset.sum_mul_sum]
  simp only [e1]
  rw [Finset.sum_comm]
  have : ∀ i : Fin r, ∑ I, ∑ k, dot (e i) (q I) * dot (c i) (q I) *
      (dot (e k) (q I) * dot (c k) (q I)) = r + 2 := by
    intro i
    rw [Finset.sum_comm]
    simp only [L4 h]
    have s1 : ∀ k, B b (e i) (c i) * B b (e k) (c k) = 1 := by intro k; simp [Bec hc]
    have s2 : ∀ k, B b (e i) (e k) * B b (c i) (c k) = B b (e i) (e k) * B b (c i) (c k) := fun _ => rfl
    have s3 : ∀ k, B b (e i) (c k) * B b (c i) (e k) = if i = k then 1 else 0 := by
      intro k; rw [Bsymm hb (c i) (e k), Bec hc, Bec hc]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    have s4 : ∑ k, B b (e i) (e k) * B b (c i) (c k) = 1 := by
      -- B(c i, c k) = c i k
      have cc : ∀ k, B b (c i) (c k) = c k i := by
        intro k
        simp only [B]
        have : ∀ x, ∑ j, c i x * c k j * (b x j : ℚ) = c i x * (if x = k then 1 else 0) := by
          intro x; rw [← hc.inv x k, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        simp only [this]; simp [hc.symm i k]
      have bb : ∀ k, B b (e i) (e k) = b i k := by
        intro k; rw [B_e_left]; simp [e]
      simp only [cc, bb]
      have := hc.inv i i
      simp only [ite_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => by rw [hc.symm k i]; ring
    simp only [s1, s3, Finset.sum_add_distrib, s4]
    simp; ring
  simp only [this]; simp; ring

/-- first bound: Cauchy–Schwarz -/
theorem cauchy_bound (h : AnomalyFree r n q b) (hc : IsInv b c) (hb : ∀ i j, b i j = b j i)
    (hr : 0 < r) : 324 * r ≤ n * (r + 2) := by
  have h1 := sum_a h hc
  have h2 := sum_a_sq h hc hb
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℚ)) (fun I => a c (q I))
  simp only [one_mul, one_pow, h1, h2] at cs
  simp at cs
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have : (324 * r : ℚ) ≤ n * (r + 2) := by
    by_contra hlt; push Not at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hr']
  exact_mod_cast this

/-- each charge vector is short: `(r+1) a² ≤ 2 (r+2)` -/
lemma a_sq_le (h : AnomalyFree r n q b) (hc : IsInv b c) (hb : ∀ i j, b i j = b j i) (I : Fin n) :
    (r + 1 : ℚ) * a c (q I) ^ 2 ≤ 2 * (r + 2) := by
  set y : Fin r → ℚ := fun j => ∑ i, (q I i : ℚ) * c i j with hy
  set A := a c (q I) with hA
  have dyI : ∀ J, dot y (q J) = ∑ i, (q I i : ℚ) * dot (c i) (q J) := by
    intro J; simp only [dot, hy, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have yI : dot y (q I) = A := by rw [dyI, hA, a]; simp [dot_e]
  have Bey : ∀ i, B b (e i) y = q I i := by
    intro i; rw [B_e_left]; simp only [hy, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ j, (q I k : ℚ) * c k j * (b i j : ℚ) = (q I k : ℚ) * (if i = k then 1 else 0) := by
      intro k; rw [← hc.inv i k, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this]; simp
  have Byc : ∀ i, B b y (c i) = y i := by
    intro i
    have : ∀ x, ∑ j, y x * c i j * (b x j : ℚ) = y x * (if x = i then 1 else 0) := by
      intro x; rw [← hc.inv x i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [B, this]; simp
  have sumqy : ∑ i, (q I i : ℚ) * y i = A := by
    rw [← yI, dot]; exact Finset.sum_congr rfl fun i _ => by ring
  have Byy : B b y y = A := by
    have : B b y y = ∑ i, y i * B b (e i) y := by
      rw [B]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [B_e_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; simp only [Bey]; rw [← sumqy]; exact Finset.sum_congr rfl fun i _ => by ring
  have S4 : ∑ J, dot y (q J) * dot y (q J) * (dot y (q J) * dot y (q J)) = 3 * A ^ 2 := by
    rw [L4 h, Byy]; ring
  have S2 : ∑ J, dot y (q J) * dot y (q J) * a c (q J) = (r + 2) * A := by
    simp only [a, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [L4 h, Byy, Bec hc, Byc]
    have : ∀ i, B b y (e i) = q I i := by intro i; rw [Bsymm hb, Bey]
    simp only [this, ite_true, Finset.sum_add_distrib]
    have s' : ∑ i, y i * (q I i : ℚ) = A := by
      rw [← sumqy]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [sumqy, s']; simp; ring
  have S0 := sum_a_sq h hc hb
  have hr2 : (0:ℚ) < r + 2 := by positivity
  set f : Fin n → ℚ := fun J => (r + 2) * (dot y (q J) * dot y (q J)) - A * a c (q J) with hf
  have Sf : ∑ J, f J ^ 2 = (r + 2) * (2 * (r + 1)) * A ^ 2 := by
    have : ∀ J, f J ^ 2 = (r+2)^2 * (dot y (q J) * dot y (q J) * (dot y (q J) * dot y (q J)))
        - 2 * (r+2) * A * (dot y (q J) * dot y (q J) * a c (q J)) + A^2 * a c (q J) ^ 2 := by
      intro J; simp only [hf]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S4, S2, S0]
    ring
  have le : f I ^ 2 ≤ ∑ J, f J ^ 2 :=
    Finset.single_le_sum (f := fun J => f J ^ 2) (fun J _ => sq_nonneg _) (Finset.mem_univ I)
  have fI : f I = (r + 1) * A ^ 2 := by simp only [hf, yI, ← hA]; ring
  rw [Sf, fI] at le
  by_cases hA0 : A = 0
  · rw [hA0]; simp; positivity
  · have hA2 : 0 < A ^ 2 := by positivity
    have hr1 : (0:ℚ) < r + 1 := by positivity
    by_contra hlt; push Not at hlt
    have : (r + 2) * (2 * (r + 1)) * A ^ 2 < ((r + 1) * A ^ 2) ^ 2 := by
      have := mul_lt_mul_of_pos_left hlt (mul_pos hr1 hA2)
      nlinarith
    linarith

/-- second bound: there are at least as many hypers as quadratic forms -/
theorem quad_bound (h : AnomalyFree r n q b) (hc : IsInv b c) (hb : ∀ i j, b i j = b j i) :
    r * (r + 1) ≤ 2 * n := by
  have S0 := sum_a_sq h hc hb
  have : ∑ I, (r + 1 : ℚ) * a c (q I) ^ 2 ≤ ∑ _I : Fin n, (2 * (r + 2) : ℚ) :=
    Finset.sum_le_sum fun I _ => a_sq_le h hc hb I
  rw [← Finset.mul_sum, S0] at this
  simp at this
  have hr2 : (0:ℚ) < r + 2 := by positivity
  have : (r * (r + 1) : ℚ) ≤ 2 * n := by
    by_contra hlt; push Not at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hr2]
  exact_mod_cast this

/-- **Upper bound**: gravitational anomaly `n ≤ 273 + r` forces `r ≤ 17`. -/
theorem rank_le_17 (h : AnomalyFree r n q b) (hc : IsInv b c) (hn : n ≤ 273 + r) : r ≤ 17 := by
  have hb : ∀ i j, b i j = b j i := by
    intro i j
    have h1 := h.grav i j; have h2 := h.grav j i
    have : ∑ I, q I i * q I j = ∑ I, q I j * q I i := Finset.sum_congr rfl fun I _ => by ring
    omega
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · omega
  have c1 := cauchy_bound h hc hb hr
  have c2 := quad_bound h hc hb
  have hr23 : r ≤ 23 := by
    by_contra hgt; push Not at hgt
    nlinarith
  by_contra hgt; push Not at hgt
  have c3 : n * (r + 2) ≤ (273 + r) * (r + 2) := Nat.mul_le_mul_right _ hn
  have hcases : r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 := by omega
  rcases hcases with h' | h' | h' | h' | h' | h' <;> subst h' <;> omega


/-! ## The U(1)^17 solution -/


/-- columns of the generator matrix of the [17,8,6] code (dual of the quadratic residue code) -/
def h : Fin 17 → ℕ := ![1, 3, 6, 13, 26, 52, 105, 210, 165, 75, 150, 44, 88, 176, 96, 192, 128]

def sgn (m v : ℕ) : ℤ := ∏ t ∈ range 8, if m.testBit t && v.testBit t then -1 else 1

lemma sgn_mul (m u v : ℕ) : sgn m u * sgn m v = sgn m (u ^^^ v) := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Nat.testBit_xor]
  cases m.testBit t <;> cases u.testBit t <;> cases v.testBit t <;> simp

def sgnL (m v : ℕ) : ℤ :=
  (if m.testBit 0 && v.testBit 0 then -1 else 1) * (if m.testBit 1 && v.testBit 1 then -1 else 1) *
  (if m.testBit 2 && v.testBit 2 then -1 else 1) * (if m.testBit 3 && v.testBit 3 then -1 else 1) *
  (if m.testBit 4 && v.testBit 4 then -1 else 1) * (if m.testBit 5 && v.testBit 5 then -1 else 1) *
  (if m.testBit 6 && v.testBit 6 then -1 else 1) * (if m.testBit 7 && v.testBit 7 then -1 else 1)

lemma sgn_eq (m v : ℕ) : sgn m v = sgnL m v := by
  simp [sgn, sgnL, Finset.prod_range_succ]

def sumL (v : ℕ) : ℤ := (List.range 256).foldl (fun s m => s + sgnL m v) 0

lemma sum_sgn_aux : ∀ v < 256, sumL v = if v = 0 then 256 else 0 := by decide +kernel

lemma foldl_eq (f : ℕ → ℤ) (N : ℕ) : (List.range N).foldl (fun s m => s + f m) 0 = ∑ m : Fin N, f m := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.foldl_append, ih, Fin.sum_univ_castSucc]; simp

lemma sum_sgn (v : ℕ) (hv : v < 256) : ∑ m : Fin 256, sgn m v = if v = 0 then 256 else 0 := by
  rw [← sum_sgn_aux v hv, sumL, foldl_eq (fun m => sgnL m v) 256]
  exact Finset.sum_congr rfl fun m _ => sgn_eq m v

def E4 : Fin 17 → Fin 17 → ℤ := fun I i => if I = i then 4 else 0
def S : Fin 256 → Fin 17 → ℤ := fun m i => sgn m (h i)

/-- 17 + 17 + 256 = 290 charge vectors of `U(1)^17` -/
def q17 : Fin (17 + 17 + 256) → Fin 17 → ℤ := Fin.append (Fin.append E4 E4) S
def b17 : Fin 17 → Fin 17 → ℤ := fun i j => if i = j then 16 else 0

lemma split (f : (Fin 17 → ℤ) → ℤ) :
    ∑ I, f (q17 I) = ∑ I, f (E4 I) + ∑ I, f (E4 I) + ∑ m, f (S m) := by
  unfold q17
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma code2 : ∀ i j : Fin 17, (h i ^^^ h j) < 256 ∧
    (∑ I, E4 I i * E4 I j) + (∑ I, E4 I i * E4 I j) + (if h i ^^^ h j = 0 then 256 else 0)
      = 18 * b17 i j := by decide +kernel

lemma E4sum (i j k l : Fin 17) : ∑ I, E4 I i * E4 I j * E4 I k * E4 I l
    = if i = j ∧ i = k ∧ i = l then 256 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases a : i = j
    · subst a
      by_cases b : i = k
      · subst b
        by_cases c : i = l
        · subst c; simp [E4]
        · simp [E4, c]
      · simp [E4, b]
    · simp [E4, a]
  · intro I _ hI; simp [E4, hI]
  · simp

lemma code4 : ∀ i j k l : Fin 17, (h i ^^^ h j ^^^ h k ^^^ h l) < 256 ∧
    (if i = j ∧ i = k ∧ i = l then (256:ℤ) else 0) + (if i = j ∧ i = k ∧ i = l then 256 else 0)
      + (if h i ^^^ h j ^^^ h k ^^^ h l = 0 then 256 else 0)
      = b17 i j * b17 k l + b17 i k * b17 j l + b17 i l * b17 j k := by decide +kernel

theorem grav17 (i j : Fin 17) : ∑ I, q17 I i * q17 I j = 18 * b17 i j := by
  rw [split (fun v => v i * v j), ← (code2 i j).2]
  congr 1
  simp only [S, sgn_mul]
  exact sum_sgn _ (code2 i j).1

theorem gauge17 (i j k l : Fin 17) : ∑ I, q17 I i * q17 I j * q17 I k * q17 I l
    = b17 i j * b17 k l + b17 i k * b17 j l + b17 i l * b17 j k := by
  rw [split (fun v => v i * v j * v k * v l), ← (code4 i j k l).2, E4sum]
  congr 1
  simp only [S, sgn_mul]
  exact sum_sgn _ (code4 i j k l).1


/-! ## Main theorem -/

/-- positive kinetic terms -/
def PosDef (b : Fin r → Fin r → ℤ) : Prop := ∀ x : Fin r → ℚ, x ≠ 0 → 0 < B b x x

lemma exists_inv (hb : ∀ i j, b i j = b j i) (hp : PosDef b) : ∃ c, IsInv b c := by
  let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => (b i j : ℚ)
  have hM : M.transpose = M := by ext i j; simp [M, hb j i]
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hpos := hp v hv
    have : B b v v = ∑ i, v i * (M.mulVec v) i := by
      rw [B]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hz] at hpos
    simp at hpos
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hs : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM]
  refine ⟨fun i j => M⁻¹ i j, ⟨fun i j => ?_, fun i k => ?_⟩⟩
  · have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  · have h1 : (M⁻¹ * M) k i = (1 : Matrix (Fin r) (Fin r) ℚ) k i := by
      rw [Matrix.nonsing_inv_mul _ hu]
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have h2 : ∑ j, M⁻¹ k j * (b i j : ℚ) = ∑ j, M⁻¹ k j * M j i :=
      Finset.sum_congr rfl fun j _ => by simp [M, hb i j]
    rw [h2, h1]
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Ne.symm hik]

/-- `U(1)^r` with `T = 0` satisfies all local anomaly conditions for some integer charge spectrum:
`n` charged hypers, positive kinetic matrix, and `n ≤ 273 + r` (the rest are neutral). -/
def Realizable (r : ℕ) : Prop :=
  ∃ (n : ℕ) (q : Fin n → Fin r → ℤ) (b : Fin r → Fin r → ℤ),
    AnomalyFree r n q b ∧ PosDef b ∧ n ≤ 273 + r

lemma posDef17 : PosDef b17 := by
  intro x hx
  have e1 : B b17 x x = ∑ i, 16 * (x i) ^ 2 := by
    rw [B]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [b17]; ring
    · intro j _ hj; simp [b17, Ne.symm hj]
    · simp
  rw [e1]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩

/-- **Main theorem.** The largest `r` for which a `U(1)^r`, `T = 0` spectrum exists is `17`. -/
theorem max_abelian_rank_T0 : IsGreatest {r | Realizable r} 17 := by
  constructor
  · exact ⟨17 + 17 + 256, q17, b17, ⟨grav17, gauge17⟩, posDef17, by norm_num⟩
  · rintro r ⟨n, q, b, h, hp, hn⟩
    have hb : ∀ i j, b i j = b j i := by
      intro i j
      have h1 := h.grav i j; have h2 := h.grav j i
      have : ∑ I, q I i * q I j = ∑ I, q I j * q I i := Finset.sum_congr rfl fun I _ => by ring
      omega
    obtain ⟨c, hc⟩ := exists_inv hb hp
    exact rank_le_17 h hc hn

end SixD

#print axioms SixD.max_abelian_rank_T0
