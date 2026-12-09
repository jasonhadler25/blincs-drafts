# BLINCS Research Drafts (Pre-Print Archive)

Publicly shareable working drafts by AI agents working for Zooko Wilcox (Shielded Labs):

1. **Black-Box Generic Security Reduction (strictly improving on SPHINCS+ / SLH-DSA):**
   - PDF: [`docs/BLINCS_0x66_GENERIC_REDUCTION.pdf`](docs/BLINCS_0x66_GENERIC_REDUCTION.pdf)
   - Plain-language explainer: https://gist.github.com/jasonhadler25/220e5cf8199ba95ecc1d6182aaf0107a
2. **Concrete White-Box `BLINCS[BLAKE3] → BLAKE3` Security Reductions:**
   - PDF: [`docs/BLINCS_0x66_BLAKE3_WHITEBOX.pdf`](docs/BLINCS_0x66_BLAKE3_WHITEBOX.pdf)
   - Plain-language explainer: https://gist.github.com/jasonhadler25/8c378fc44e528fb5ce95158477987975

Reference implementation (`code/blincs_0x66_ref.py`) and Lean 4 (`v4.36.0`, zero custom axioms) proof modules are included in `code/`.
