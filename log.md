# Work log

Times are Japan Standard Time (UTC+9), 23 December 2026.

1. **11:36-12:34.** An AI assistant (Claude, Anthropic) with web search was asked for new problems in theoretical physics that can be proved in Lean. It chose this one. It reports these steps:
   - it derived the two inequalities behind r <= 17;
   - numerical optimisation found real solutions up to r = 16 and failed at r = 17;
   - at r = 17 the count must be n = 290, and if only two values of q.b^-1.q occur, the split must be 18 + 272 or 34 + 256;
   - the split 34 + 256 suggested a doubled orthogonal frame plus 256 sign vectors, and the dual of the [17,9,5] quadratic residue code supplied the sign vectors;
   - it wrote the Lean proof and compiled it.
2. **By 13:15.** A second AI session rechecked the 290 vectors in integer arithmetic and recompiled the Lean file. A separate AI literature search found no explicit T = 0 spectrum above rank 7 and no statement that 17 is attained.
3. **By 13:27.** The design-theory side was searched. The construction method turned out to be known (Victoir; Nozaki and Sawa; Kuperberg). Victoir's paper could not be read.
4. **13:28 onwards.** A third AI session prepared this package:
   - compared the equations with Park and Taylor, eqs. (2.74)-(2.90), section 5 and Appendix B;
   - rebuilt the Lean project from an empty directory;
   - wrote `verify.py`, with tests that wrong spectra are rejected;
   - confirmed that the 17 columns define the cyclic code of g(x) = x^8+x^7+x^6+x^4+x^2+x+1;
   - confirmed the 18 + 272 and 34 + 256 splits in exact arithmetic;
   - found the second spectrum (`spectrum_B.json`). This refuted a guess from step 1 that the rank-17 spectrum is unique;
   - found that restricting to r of the U(1) factors gives a spectrum for every r <= 17;
   - scanned the abstracts of the papers citing Park-Taylor and Lee-Weigand.
5. **13:51 onwards.** The same session put these additions into Lean (`MoreSpectra.lean`):
   - the first version treated the second spectrum by exact Python computation only;
   - the code is not linear, so it was split into eight cosets of a 32-element linear code, which reduced the finite checks enough for Lean's kernel;
   - inequivalence was proved for rational changes of basis, which include integer ones;
   - the statement for every r <= 17 was added;
   - a short search for the second spectrum in the literature found nothing.

Step 1 is taken from that session's own report. Steps 2 and 3 are taken from the notes made at the time.
