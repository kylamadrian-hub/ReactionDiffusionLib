# Lam–Lou: *Introduction to Reaction-Diffusion Equations*

A Lean 4 formalization of

> K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations: Theory and Applications to
> Spatial Ecology and Evolutionary Biology*, Lecture Notes on Mathematical Modelling in the Life
> Sciences, Springer, Cham, 2022,
> [doi:10.1007/978-3-031-20422-7](https://doi.org/10.1007/978-3-031-20422-7).

Results are numbered as in the book. Each numbered result is stated as printed: hypotheses may
only be weakened or encoded equivalently. Proofs may take a different route from the book's.
Everything is proved from Mathlib and ReactionDiffusionLib, using only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## What is in this folder now

This folder is the part of the formalization that other projects in this library already use.

| Folder | Contents |
| --- | --- |
| `Ch01/` | Chapter 1 definitions: parabolic operators, classical, strong and generalized sub- and supersolutions, and oblique-derivative boundary problems with their principal eigenvalue |
| `Ch02/` | Strong solutions of periodic-parabolic problems (Chapter 2) |
| `Huska06/` | Lemma 3.2 of J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on Lipschitz domains*, J. Differential Equations 226 (2006) 541–557 (cited in Chapter 1): our statements modelled on it, nonnegative and positive versions |
| `Internal/` | Proofs: comparison and strong maximum principles, Hopf lemma, Harnack inequality, Krylov–Safonov estimates, the generalized maximum principle, principal eigenvalues, dependence on parameters and diffusion rate, and the evolution and source-solution tools of Chapters 2–3 |

The oblique-derivative problem has its own Palomar entry; see `Palomar/ObliqueRobin/`.

## Roadmap

Status on 30 December 2026. "Proved" means that every numbered result of the named section is a
theorem in Lean, checked by the kernel, with no `sorry`. Order: Chapters 2–4, then the appendices,
then Chapters 5–10. Proved parts that are not yet in this folder are
being prepared for release.

| Part of the book | Status |
| --- | --- |
| **Ch. 1** The Maximum Principle and the Principal Eigenvalues for Single Equations | Proved: all numbered results of §§1.1–1.3 (43 statements; theorems, lemmas, propositions, corollaries and remarks with mathematical content). The definitions are public here; the theorems are being prepared for release. |
| Húska (2006), Lemmas 3.1, 3.2, 3.5, Propositions 3.6, 3.7 | Proved; used in Chapter 1. Lemma 3.2 is public here. |
| **Ch. 2** The Principal Eigenvalue for Periodic-Parabolic Problems | §2.1 proved (Theorem 2.1.1). §§2.2–2.3 (qualitative properties; two-species competition): statements frozen; Remarks 2.2.4, 2.2.6 proved, 14 to go. |
| **Ch. 3** The Maximum Principle and the Principal Eigenvalue for Systems | §§3.1–3.2 proved: Theorems 3.1.2, 3.1.4, 3.1.5, 3.2.1, 3.2.2, 3.2.4–3.2.6, 3.2.8, Lemmas 3.2.9, 3.2.10, Corollary 3.2.11, Remarks 3.1.3, 3.2.3, 3.2.7. §3.3 (competitive systems): Theorems 3.3.1, 3.3.2, 3.3.3, 3.3.4(i) proved; 3.3.4(ii) to go. |
| **Ch. 4** The Principal Floquet Bundle for Parabolic Equations | Statements frozen; Lemma 4.3.1 and Theorem 4.2.2 (Harnack inequality, decomposition) proved, 8 to go. Theorem 4.3.4 waits for parabolic Hölder spaces on $\bar\Omega\times\mathbb{R}$. |
| **Ch. 5** The Logistic Equation With Diffusion | Planned, after the appendices. |
| **Ch. 6** Spreading in Homogeneous and Shifting Environments | Planned. |
| **Ch. 7** The Lotka–Volterra Competition-Diffusion Systems for Two Species | Planned. |
| **Ch. 8** Dynamics of Phytoplankton Populations | Planned. |
| **Ch. 9** Elements of Adaptive Dynamics | Planned. |
| **Ch. 10** Selection-Mutation Models | Planned. |
| **App. A** The Fixed Point Index | Next after Ch. 2–4. |
| **App. B** The Krein–Rutman Theorem | §B.3 proved (Theorems B.3.1, B.3.2, B.3.4). §B.4 (Theorem B.4.1 and its lemmas and corollaries): next after Ch. 2–4. |
| **App. C** Subhomogeneous Dynamics | Proved (all of App. C): Lemma C.1.2, Theorems C.1.3, C.2.1, Corollaries C.1.4, C.1.5, C.2.2, C.2.3. |
| **App. D** Existence of Connecting Orbits | Next after Ch. 2–4. |
| **App. E** Abstract Competition Systems in Ordered Banach Spaces | §E.1 proved (Lemmas E.1.4, E.1.5, E.1.11, E.1.14, Theorems E.1.7, E.1.15–E.1.17, Proposition E.1.9, Corollaries E.1.8, E.1.10, E.1.18). §E.2 (continuous-time systems): next after Ch. 2–4. |

## Corrections

Corrections to the book, including those found during the formalization, are collected in the
errata: [lamlou_errata.pdf](lamlou_errata.pdf) (December 2026). Any
correction a Lean statement depends on is recorded in `docs/ERRATA-AND-DEVIATIONS.md`.
