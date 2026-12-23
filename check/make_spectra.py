"""Write the two rank-17 charge spectra to ../data as JSON (standard library only).

A: 17 columns x^i mod g(x) over F_2, g = x^8+x^7+x^6+x^4+x^2+x+1, a factor of x^17-1.
   The binary code with these parity-check columns is a [17,9,5] cyclic (quadratic residue) code.
B: an all-ones column followed by the 16 columns of the Nordstrom-Robinson code,
   listed in the order used in the Lean file (8 cosets of a 32-element linear code).
   nordstrom_robinson() rebuilds the same set as the Gray image of the Z_4 octacode.
Each spectrum is the 17 vectors 4e_i, each taken twice, followed by 256 vectors with entries +-1.
"""
import itertools, json, pathlib

R = 17
FRAME = [[4 * (i == j) for i in range(R)] for j in range(R)] * 2
B16 = [[16 * (i == j) for j in range(R)] for i in range(R)]


def mod2(a, g):
    while a.bit_length() >= g.bit_length():
        a ^= g << (a.bit_length() - g.bit_length())
    return a


COLS = [1, 3, 6, 13, 26, 52, 105, 210, 165, 75, 150, 44, 88, 176, 96, 192, 128]  # as in the Lean file
G_POLY = 0b111010111


def signs_a():
    return [[(-1) ** bin(m & c).count("1") for c in COLS] for m in range(256)]


U = [0, 11, 19, 13, 21, 31, 7, 14, 22, 25, 1, 26, 2, 28, 4, 8, 16]      # as in the Lean file
REP = [0, 946, 2236, 2920, 8494, 8932, 10354, 11230]                      # as in the Lean file


def signs_b():
    return [[(-1) ** (bin(k & U[i]).count("1") + (c >> i & 1)) for i in range(R)] for c in REP for k in range(32)]


def nordstrom_robinson():
    """All-ones column followed by the Gray image of the octacode."""
    gen = [[1, 0, 0, 0, 3, 1, 2, 1], [0, 1, 0, 0, 1, 2, 3, 1],
           [0, 0, 1, 0, 3, 3, 3, 2], [0, 0, 0, 1, 2, 3, 1, 1]]
    gray = {0: (1, 1), 1: (1, -1), 2: (-1, -1), 3: (-1, 1)}
    rows = []
    for c in itertools.product(range(4), repeat=4):
        word = [sum(a * row[j] for a, row in zip(c, gen)) % 4 for j in range(8)]
        rows.append([1] + [s for x in word for s in gray[x]])
    return rows


def same_code_as_cyclic():
    """The columns COLS and x^i mod G_POLY satisfy the same linear relations over F_2."""
    cyc = [mod2(1 << i, G_POLY) for i in range(R)]

    def xor(cols, x):
        t = 0
        for i in range(R):
            if x >> i & 1:
                t ^= cols[i]
        return t
    return all((xor(COLS, x) == 0) == (xor(cyc, x) == 0) for x in range(1 << R))


if __name__ == "__main__":
    out = pathlib.Path(__file__).resolve().parent.parent / "data"
    out.mkdir(exist_ok=True)
    for name, s in (("spectrum_A", signs_a()), ("spectrum_B", signs_b())):
        (out / (name + ".json")).write_text(json.dumps({"b": B16, "charges": FRAME + s}) + "\n")
        print("wrote", name)
    print("spectrum A columns give the cyclic code of g(x):", same_code_as_cyclic())
    print("spectrum B sign vectors are the all-ones column and the Nordstrom-Robinson code:",
          sorted(signs_b()) == sorted(nordstrom_robinson()))
