**Essential**

- **I: say why the work was done as one integrated effort before II asks for it.** The card "Why work across levels?" (#120) has no slot in the outline I. As written, II's organizing question ("Which choice changed because another part of the system had to work?") is the first time readers hear the reason. Add it as I.5 or at the end of I.2. Two cautions must travel with it. The #120 note was posted by `jasonhadler25` and attributed to Zooko. That reading differs from the issue opener's and from the later corrections. Also, I.4 should say that the priority list settles design conflicts and is not the reading order. II.E (failures, priority 4) comes after II.D (embedded, priority 5), and readers will notice.
- **Terms used before they are explained.** I.2 and I.4 use SPHINCS+/SLH-DSA, MU-EUF-CMA, "stateless," circuits and R1CS without explanation. II.A.1 assumes WOTS, FORS and the hypertree. Use the card's "Inheritance" vocabulary at the start of II.A.1, with no sizes or shapes, and state priority 1 in plain words in I.4. Keep `[8,8,14]` and the wire ledger in D.1/D.2 only, since the author objected to tree shapes up front. Also keep "`U` counts keypairs, not people or a PKI register" in II.A.1. Without it, E.1 gets confused.
- **III vs II.A: state the difference in III's header.** II.A asks which assumptions would be enough. III asks which statement a proof checker accepted, and how far that statement is from the deployed bytes.
  - Move "white-box formal results" out of III.3 and into III.1's table of proved objects, with a cross-reference to II.B.3. Placed under implementation, it loses the distinction between what the solver reported, what was certificate-checked and what the prover assumed.
  - III.2 must keep the specialization boundary: N = 128 only, one shared short-input function rather than three independent plugins, and the quantum, simulator and adaptive-coverage steps still argued on paper.
  - "Independent" may overclaim. "Same objective, different formulations" is safer.
  - Keep the warning that the 117 count is not 117 results each checked twice.
- **Credit (II.B, II.D, I.2).** Put Devon Jonte's credit at the head of II.B so it covers B.1–B.3, not just B.1.
  - Keep apart Jonte's review that led to adoption (r1 → review → r2) and later corroboration (#120 follow-up, Study V8, PR 128).
  - B.2 must label W1–W3 as proposed research guidance. P1–P5 are the Spec's requirements.
  - Credit Joseph Johnston in D.2 (routing and pooling) and Daira-Emma Hopwood in I.2 (the reason for relying only on hashing).

**Optional**

- **Regroup D.** The pooled vs per-chain R1CS comparison is what the fixed chain populations buy, so move it into D.2 and leave D.4 to microcontrollers.
  - Replace "cost still unpriced" with: hash cores priced (5.77M vs 10.93M), routing and checks not yet priced, no end-to-end count.
  - In D.5, keep the open provenance question for snapshot 6264835 in view.
  - Also keep analytical, emulated and compiled embedded figures separate.
- **E: two small fixes.** E.2 should read "state *or source*", as the brief requires. E.3 should keep "MUST / SHOULD / Rust default" separate, and record what the Spec's §7.3 illustration repeats compared with what the Rust code repeats.
