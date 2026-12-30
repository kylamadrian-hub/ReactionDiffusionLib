# Liu–Liu–Lam: spreading of two and three competing species with several fronts

Eight theorems of three papers by Q. Liu, S. Liu and K.-Y. Lam:

> **I.** Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
> fronts I: a geometric optics approach*, Discrete Contin. Dyn. Syst. **40** (2020), no. 6,
> 3683–3714, [doi:10.3934/dcds.2020050](https://doi.org/10.3934/dcds.2020050);
> [arXiv:1908.05025v2](https://arxiv.org/abs/1908.05025v2). Theorems 1.3 and 1.4.
>
> **II.** S. Liu, Q. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
> fronts II: exponentially decaying initial data*, J. Differential Equations **303** (2021),
> 407–455, [doi:10.1016/j.jde.2021.09.023](https://doi.org/10.1016/j.jde.2021.09.023);
> [arXiv:1908.05026v3](https://arxiv.org/abs/1908.05026v3). Theorems 1.3 and 1.5.
>
> **III.** Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model
> with three species*, J. Differential Equations **271** (2021), 665–718,
> [doi:10.1016/j.jde.2020.09.008](https://doi.org/10.1016/j.jde.2020.09.008);
> [arXiv:1910.04217v2](https://arxiv.org/abs/1910.04217v2). Theorems 1.2, A, B and C.

Interactive figure: [the optimal trajectory behind the nonlocally pulled speed of Paper I](https://www.asc.ohio-state.edu/lam.184/paper/lll-spreading-interactive/optimal-trajectory.html). The path that sets the speed of the slower front rides the faster front for a while and only then turns back, so that speed depends on the habitat far ahead of the slower front.

[![The optimal trajectory as the dispersal of the faster species increases](optimal-trajectory.gif)](https://www.asc.ohio-state.edu/lam.184/paper/lll-spreading-interactive/optimal-trajectory.html)

The statements were checked against the arXiv versions listed above; theorem, equation and page
numbers are theirs. The published version of III omits Theorem C (the explicit formula for the
speed $s_{\mathrm{nlp}}$), which the arXiv version contains. Everything is proved in Lean from
Mathlib and ReactionDiffusionLib, with the axioms `propext`, `Classical.choice` and `Quot.sound`
only; no result is assumed.

## The systems

**I and II.** For $d, r \gt 0$ and $0 \lt a, b \lt 1$, the Lotka–Volterra competition–diffusion
system

$$\partial_t u - \partial_{xx} u = u(1 - u - av), \qquad \partial_t v - d\,\partial_{xx} v = rv(1 - bu - v), \qquad t \gt 0,\ x \in \mathbb{R},$$

with the coexistence state $(k_1, k_2) = \bigl((1-a)/(1-ab), (1-b)/(1-ab)\bigr)$. In I the data
satisfy $(\mathrm{H}_\infty)$: $u_0$ is positive on a left half-line and vanishes on a right
half-line, $v_0 \not\equiv 0$ has compact support. In II they satisfy $(\mathrm{H}_\lambda)$: both
are positive and decay exponentially, $u_0 \sim e^{-\lambda_u x}$ at $+\infty$,
$v_0 \sim e^{\lambda_v^- x}$ at $-\infty$ and $v_0 \sim e^{-\lambda_v^+ x}$ at $+\infty$; the
rates determine the speeds $\sigma_1, \sigma_2, \sigma_3$ of (1.3) of II.

**III.** For positive constants with $d_3 r_3 \lt 1 \lt d_1 r_1$, $a_{21} \lt 1 \lt a_{12}$ and
$a_{31} + a_{32} \lt 1$ (the standing assumption (1.2)), the three-species system (1.1)

$$\partial_t u_1 - d_1 \partial_{xx} u_1 = r_1 u_1(1 - u_1 - a_{12}u_2 - a_{13}u_3), \quad \partial_t u_2 - \partial_{xx} u_2 = u_2(1 - a_{21}u_1 - u_2 - a_{23}u_3), \quad \partial_t u_3 - d_3 \partial_{xx} u_3 = r_3 u_3(1 - a_{31}u_1 - a_{32}u_2 - u_3).$$

The data of $u_1, u_2$ have compact support; $u_3(0, \cdot)$ has compact support or decays like
$e^{-\lambda x}$, $\lambda \in (0, \infty]$. The speed $s_{\mathrm{nlp}}$ is the free boundary
point of the variational inequality (1.9),
$\min\lbrace \rho - s\rho' + d_3\lvert\rho'\rvert^2 + \mathcal{R}(s), \rho\rbrace = 0$ on
$(0, \infty)$, $\rho(0) = 0$, $\rho(s)/s \to \lambda$, in the viscosity sense of Definition 2.1.

A solution is a bounded classical solution: continuous on $[0,\infty) \times \mathbb{R}$, of class
$C^{1,2}$ on $(0,\infty) \times \mathbb{R}$, satisfying the equations pointwise there
(`ReactionDiffusionLib.Competition.IsLVClassicalSolution`,
`ReactionDiffusionLib.Competition.IsLVnClassicalSolution`). A limit
$\lim_{t\to\infty} \sup_{x \in A(t)} \lvert g(t,x)\rvert = 0$ is written
`∀ η > 0, ∀ᶠ t in atTop, ∀ x ∈ A(t), |g t x| ≤ η`. The minimal wave speeds
$c_{\mathrm{LLW}}$, $\tilde c_{\mathrm{LLW}}$, $\hat c_{\mathrm{LLW}}$ and the maximal and minimal
spreading speeds $\overline{c}_3$, $\underline{c}_3$ are not introduced as numbers: each statement
that involves them is written, equivalently, through the set of speeds whose infimum or supremum
they are (speeds of nonnegative traveling waves, resp. the sets `upperSpeedSet`,
`lowerSpeedSet`). Likewise $\rho_{\mathrm{nlp}}$ is not introduced as an object: the statements
quantify over all solutions $\rho$ of (1.9), and Theorem C asserts that one exists.

## What is formalized

| Paper result | Content | Declaration |
| --- | --- | --- |
| I, Theorem 1.3 ($dr \gt 1$) | three fronts at $c_1 = 2\sqrt{dr}$, $c_2 = \max\lbrace c_{\mathrm{LLW}}, c_{\mathrm{nlp}}\rbrace$, $c_3 = -\tilde c_{\mathrm{LLW}}$: $(0,0)$, $(0,1)$, $(k_1,k_2)$, $(1,0)$ from right to left | `LiuLiuLam.I.thm1_3` |
| I, Theorem 1.4 ($dr = 1$) | two fronts at $2$ and $-\tilde c_{\mathrm{LLW}}$: $(0,0)$, $(k_1,k_2)$, $(1,0)$ | `LiuLiuLam.I.thm1_4` |
| II, Theorem 1.3 ($\sigma_1 \gt \sigma_2$) | three fronts at $c_1 = \sigma_1$, $c_2 = \max\lbrace c_{\mathrm{LLW}}, \hat c_{\mathrm{nlp}}\rbrace$, $c_3 = -\max\lbrace \tilde c_{\mathrm{LLW}}, \sigma_3\rbrace$ | `LiuLiuLam.II.thm1_3` |
| II, Theorem 1.5 ($\sigma_1 = \sigma_2$) | two fronts at $\sigma_1$ and $-\max\lbrace \tilde c_{\mathrm{LLW}}, \sigma_3\rbrace$ | `LiuLiuLam.II.thm1_5` |
| III, Theorem 1.2 | the two faster species spread at $c_1 = 2\sqrt{d_1r_1}$ and $c_2 = \hat s_{\mathrm{nlp}}(c_1)$, and $\overline{c}_3 \le \sigma_3(\lambda) \lt c_2$, i.e. $(\mathrm{H}_{c_1,c_2,\lambda})$ holds | `LiuLiuLam.III.thm1_2` |
| III, Theorem A | under $(\mathrm{H}_{c_1,c_2,\lambda})$, $d_1 = 1$, $a_{31}a_{12} \le a_{32}$: $2\sqrt{d_3r_3(1-a_{31}-a_{32})} \le \underline{c}_3 \le \overline{c}_3 \le \max\lbrace s_{\mathrm{nlp}}, c_{\mathrm{LLW}}\rbrace \lt c_2$, the zone limits, and $\underline{c}_3 = \overline{c}_3 = s_{\mathrm{nlp}}$ if $s_{\mathrm{nlp}} \ge c_{\mathrm{LLW}}$ | `LiuLiuLam.III.thmA` |
| III, Theorem B | if $a_{13}, a_{23} \gt 1$: $\underline{c}_3 \ge 2\sqrt{d_3r_3}\sqrt{1-a_{31}-a_{32}}$ and $(u_1,u_2,u_3) \to (0,0,1)$ behind $\underline{c}_3$ | `LiuLiuLam.III.thmB` |
| III, Theorem C | explicit formula (1.17)–(1.18) for $s_{\mathrm{nlp}}(c_1,c_2,\lambda)$, under $\sigma_3(\lambda) \lt c_2$ | `LiuLiuLam.III.thmC` |

Each Lean docstring quotes the printed statement and lists every encoding choice. The differences
from the printed statements are recorded in
[`docs/ERRATA-AND-DEVIATIONS.md`](../../../docs/ERRATA-AND-DEVIATIONS.md#liuliulam). All are
equivalent reformulations or weaker hypotheses, except one added hypothesis:

* **Theorem C of III** is formalized with the hypothesis $\sigma_3(\lambda) \lt c_2$
  (Definition 1.4(i) of III, the setting of Theorem A, where Theorem C is used). The authors
  assumed it implicitly; without it the formula (1.17) can be negative while
  $s_{\mathrm{nlp}} \ge 0$ (entry LLL-E1).
* In I, Theorem 1.3 and II, Theorem 1.3 the printed "$c_3 \in \mathbb{R}$" is part of the
  conclusion: some nonnegative traveling wave from $(k_1, k_2)$ to $(1, 0)$ exists.
* In III, Theorem 1.2 the hypothesis $\hat c_{\mathrm{LLW}} = 2\sqrt{1-a_{21}}$ is used in the
  weaker form $\hat c_{\mathrm{LLW}} \le 2\sqrt{1-a_{21}}$; Theorem C keeps only the parts of
  (1.2) that concern its parameters.
* The envelopes $\mathcal{R}^\ast$, $\mathcal{R}_\ast$ of Definition 2.1 of III are the upper and
  lower semicontinuous envelopes (the limits include the point itself), and the definition
  includes the local boundedness of $\mathcal{R}$ that the paper assumes.

## Definitions

Paper-specific definitions (this folder): for I, [`cNlp`](I/CNlp.lean),
[`llwSpeeds`](I/LlwSpeeds.lean), [`llwTildeSpeeds`](I/LlwTildeSpeeds.lean),
[`SatisfiesHInfty`](I/SatisfiesHInfty.lean); for II, [`sigma1`](II/Sigma1.lean),
[`sigma2`](II/Sigma2.lean), [`sigma3`](II/Sigma3.lean), [`lambdaTildeNlp`](II/LambdaTildeNlp.lean),
[`cHatNlp`](II/CHatNlp.lean), [`simExpAtTop`](II/SimExpAtTop.lean),
[`simExpAtBot`](II/SimExpAtBot.lean), [`SatisfiesHLambda`](II/SatisfiesHLambda.lean); for III,
[`IsSolution`](III/IsSolution.lean), [`SatisfiesH`](III/SatisfiesH.lean),
[`SatisfiesHc1c2`](III/SatisfiesHc1c2.lean), [`sigma3`](III/Sigma3.lean),
[`sHatNlp`](III/SHatNlp.lean), [`hatLlwSpeeds`](III/HatLlwSpeeds.lean),
[`calR`](III/CalR.lean), [`IsRhoNlp`](III/IsRhoNlp.lean), [`auxStar`](III/AuxStar.lean),
[`llwSpeeds3`](III/LlwSpeeds3.lean), [`zeta1`](III/Zeta1.lean), [`zeta2`](III/Zeta2.lean),
[`lambdaNlp1`](III/LambdaNlp1.lean), [`lambdaNlp2`](III/LambdaNlp2.lean),
[`sNlpFormula`](III/SNlpFormula.lean). General definitions added for these papers:
[`IsLVnClassicalSolution`](../../Competition/IsLVnClassicalSolution.lean) and
[`IsLVWaveConnecting`](../../Competition/IsLVWaveConnecting.lean) (folder `Competition/`),
[`upperSpeedSet`](../../Spreading/UpperSpeedSet.lean) and
[`lowerSpeedSet`](../../Spreading/LowerSpeedSet.lean) (folder `Spreading/`),
[`IsSpeedVISolution`](../../Viscosity/IsSpeedVISolution.lean) (folder `Viscosity/`). Library
definitions also used: `ReactionDiffusionLib.Competition.IsC12On`,
`ReactionDiffusionLib.Competition.IsLVClassicalSolution`, `ReactionDiffusionLib.IsLVTravelingWave`,
`lvUStar`, `lvVStar`.

## Lean statements

The statements below are verbatim from the files of this folder, up to the proof (each proof is
a one-line call to the provider module `ReactionDiffusionLib.Proof.LiuLiuLam_*`).

```lean
theorem thm1_3 {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hdr : 1 < d * r) (hH : SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ((llwTildeSpeeds d r a b).Nonempty ∧
      (∀ c' ∈ llwTildeSpeeds d r a b, 2 * Real.sqrt (d * r * (1 - b)) ≤ c') ∧
      -(2 * Real.sqrt (d * r * (1 - b))) < 0 ∧ 0 < 2 * Real.sqrt (1 - a) ∧
      (2 * Real.sqrt (1 - a) ≤ cNlp d r a ∨
        ∀ c' ∈ llwSpeeds d r a b, 2 * Real.sqrt (1 - a) ≤ c') ∧
      (cNlp d r a ≤ 2 ∧ ∀ c > (2 : ℝ), ∃ c' ∈ llwSpeeds d r a b, c' < c) ∧
      2 < 2 * Real.sqrt (d * r)) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (2 * Real.sqrt (d * r) + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ c₀ : ℝ, cNlp d r a < c₀ → (∃ c' ∈ llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (2 * Real.sqrt (d * r) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ cm cp : ℝ, (∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < cNlp d r a ∨ ∃ c₁ > cp, ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η)
```

```lean
theorem thm1_4 {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hdr : d * r = 1) (hH : SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (2 + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ cm : ℝ, (∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < (2 - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η)
```

```lean
theorem thm1_3 {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : sigma2 lu < sigma1 d r lvp) (hH : SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ((llwTildeSpeeds d r a b).Nonempty ∧
      (0 < sigma3 d r b lvm ∨ ∃ c₁ > (0 : ℝ), ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') ∧
      (0 < cHatNlp a (sigma1 d r lvp) lu ∨ ∃ c₁ > (0 : ℝ), ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') ∧
      (cHatNlp a (sigma1 d r lvp) lu < sigma1 d r lvp ∧
        ∃ c' ∈ llwSpeeds d r a b, c' < sigma1 d r lvp)) ∧
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (sigma1 d r lvp + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ c₀ : ℝ, cHatNlp a (sigma1 d r lvp) lu < c₀ → (∃ c' ∈ llwSpeeds d r a b, c' < c₀) →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
        x < (sigma1 d r lvp - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ cm cp : ℝ,
      (-cm < sigma3 d r b lvm ∨ ∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      (cp < cHatNlp a (sigma1 d r lvp) lu ∨ ∃ c₁ > cp, ∀ c' ∈ llwSpeeds d r a b, c₁ ≤ c') →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x → x < cp * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, sigma3 d r b lvm < -cm → (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η)
```

```lean
theorem thm1_5 {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hσ : sigma1 d r lvp = sigma2 lu) (hH : SatisfiesHLambda lu lvp lvm u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
        (sigma1 d r lvp + ε) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ cm : ℝ,
      (-cm < sigma3 d r b lvm ∨ ∃ c₁ > -cm, ∀ c' ∈ llwTildeSpeeds d r a b, c₁ ≤ c') →
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x →
        x < (sigma1 d r lvp - ε) * t →
        |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η) ∧
    (∀ cm : ℝ, sigma3 d r b lvm < -cm → (∃ c' ∈ llwTildeSpeeds d r a b, c' < -cm) →
      ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η)
```

```lean
theorem thm1_2 {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞}
    {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (hlin : ∀ c > 2 * Real.sqrt (1 - a₂₁), ∃ c' ∈ hatLlwSpeeds d₁ r₁ a₁₂ a₂₁, c' < c)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c > sigma3 d₃ r₃ lam, ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      SatisfiesHc1c2 d₃ r₃ (2 * Real.sqrt (d₁ * r₁)) (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁))) lam
        u₀ u
```

```lean
theorem thmA {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {c₁ c₂ : ℝ}
    {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ} {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (hd₁₁ : d₁ = 1) (ha₃₁₂ : a₃₁ * a₁₂ ≤ a₃₂) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hH : SatisfiesHc1c2 d₃ r₃ c₁ c₂ lam u₀ u) :
    ((∀ c < 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₁ - a₃₂)), ∃ c' ∈ lowerSpeedSet (u 2), c < c') ∧
      (∀ c ∈ lowerSpeedSet (u 2), ∀ c' ∈ upperSpeedSet (u 2), c ≤ c') ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
        |u 0 t x| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
        x < (c₁ - ε) * t → |u 0 t x - 1| + |u 1 t x| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ upperSpeedSet (u 2), c' < c₀) → ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (c₂ - ε) * t →
          |u 0 t x| + |u 1 t x - 1| + |u 2 t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') →
        ∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → δ ≤ u 2 t x)) ∧
    ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
      (∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, (∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      (sSup {s | 0 ≤ s ∧ ρ s = 0} < c₂ ∧ ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c₂) ∧
      ((∀ c > sSup {s | 0 ≤ s ∧ ρ s = 0}, ∃ c' ∈ llwSpeeds3 d₃ r₃ a₂₁ a₂₃ a₃₂, c' < c) →
        IsLUB (lowerSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}) ∧
          IsGLB (upperSpeedSet (u 2)) (sSup {s | 0 ≤ s ∧ ρ s = 0}))
```

```lean
theorem thmB {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
    {u : Fin 3 → ℝ → ℝ → ℝ}
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hdr₃ : d₃ * r₃ < 1) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (ha₃ : a₃₁ + a₃₂ < 1)
    (ha₁₃₁ : 1 < a₁₃) (ha₂₃₁ : 1 < a₂₃)
    (hu₀ : ∀ i, Continuous (u₀ i) ∧ ∀ x, u₀ i x ∈ Set.Icc (0 : ℝ) 1) (hu₃ : u₀ 2 ≠ 0)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    (∀ c < 2 * Real.sqrt (d₃ * r₃) * Real.sqrt (1 - a₃₁ - a₃₂), ∃ c' ∈ lowerSpeedSet (u 2),
      c < c') ∧
    ∀ c₀ : ℝ, (∃ c' ∈ lowerSpeedSet (u 2), c₀ < c') → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      0 < x → x < c₀ * t → |u 0 t x| + |u 1 t x| + |u 2 t x - 1| ≤ η
```

```lean
theorem thmC {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}
    (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (hdr₃ : d₃ * r₃ < 1)
    (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) :
    (∃ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) ∧
      ∀ ρ : ℝ → ℝ, IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ →
        sSup {s | 0 ≤ s ∧ ρ s = 0} = sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam
```

## Dependency graph

[![Dependency graph of the formalization](dependency_graph.png)](dependency_graph.svg)

Source: [`dependency_graph.tex`](dependency_graph.tex) (TikZ; PNG version
[`dependency_graph.png`](dependency_graph.png)). Blue: the theorems formalized; orange: parts of
the proofs where the Lean route differs from the papers'; red: the corrected steps of the proof of
Theorem A and the added hypothesis of Theorem C; green: results of ReactionDiffusionLib and
Mathlib. The complete graph is the import graph of `Internal/`.

## Proof routes

The statements are the papers'; most proofs follow a different route, chosen for the
formalization. The new parts use comparison on bounded boxes and on moving domains, explicit sub-
and super-solutions and testing arguments; they use no limits of translates of solutions and no
half-relaxed limits (the Girardin–Lam results that they reuse do use compactness of translates and
Liouville theorems).

* **Coexistence zones** (I, II; `Internal/Coexist.lean`, `Internal/ICoexist.lean`): lower and upper
  bounds on cones, improved by comparison on bounded parabolic boxes; one step contracts the
  largest deviation from $(k_1, k_2)$ by the factor $\max\lbrace a, b\rbrace$. This replaces the
  limits of translates and the Liouville theorem for the coexistence state (I, Lemma 2.3).
* **Left zones** (I, II; `Internal/ISwap.lean`, `Internal/IPair.lean`, `Internal/ILeft.lean`,
  `Internal/IILeft.lean`): the species are exchanged and the line reflected; the comparison uses an
  "enlarged pair" built from a strictly monotone wave in place of the $\delta$-perturbed systems
  and the continuity of their minimal speeds.
* **Middle zones** (I, II; `Internal/IMid*.lean`, `Internal/IIMid*.lean`) and **III, Theorem 1.2**
  (`Internal/Thm12*.lean`): the route of the Girardin–Lam formalization
  (`Papers/GirardinLam/`, second limit of Theorem 1.1): a slow-tail traveling wave used as a
  super-pair on a moving strip. III, Theorem 1.2 is proved through the compact-data variant of
  II, Theorem 7.1 that it needs (forcing $\sigma_3(\lambda) \lt \hat s_{\mathrm{nlp}}(c_1)$,
  convergence to $(0, 1)$ behind the second front).
* **Rate functions** (`Internal/Rate*.lean`): $w_\ast(s) = \liminf -\log w(t, st)/t$ and
  $w^\ast$, along $t \to \infty$ and $s' \to s$, are viscosity super- and sub-solutions of the
  speed inequality, proved by testing with exponential sub- and super-solutions on cones.
* **Viscosity solutions in the speed variable** (`Internal/SpeedVI*.lean`): comparison with
  barriers, outflow boundaries and explicit solutions glued from pieces, by testing arguments
  only (no Rademacher theorem).
* **III, Theorem C** (`Internal/ThmC*.lean`): an explicit solution of (1.9) built piece by piece,
  upper and lower barriers region by region (smoothed at the concave kink when $a_{31} \gt a_{32}$),
  and identification of the free boundary point with (1.17) branch by branch.
* **III, Theorem A** (`Internal/ThmA*.lean`): Lemma 3.12 is used with the cap $1 - a_{21}$ (see
  the errata entry LLL-E2) and with Lemma A.2 proved for every $a_{23} \gt 0$: the comparison is
  applied to $(u_2, u_3)$ directly, with a truncated sub-solution when $a_{23} \ge 1 - a_{21}$; the
  left-edge order needed when $a_{23} \lt 1 - a_{21}$ is proved. Proposition A.4 is proved in the
  $\inf$ form (entry LLL-E3). The continuity argument in $\mu$ of Proposition 3.16 is replaced by a
  shifted Theorem C barrier.
* **III, Theorem B** (`Internal/ThmB*.lean`): comparison on bounded boxes with explicit sub- and
  super-solutions and an iteration on cones, in place of the limits of translates.

## Errata

Three errata are recorded in
[`docs/ERRATA-AND-DEVIATIONS.md`](../../../docs/ERRATA-AND-DEVIATIONS.md#liuliulam), all in III:
Theorem C needs the hypothesis $\sigma_3(\lambda) \lt c_2$, which the authors assumed implicitly
and which the Lean statement includes (LLL-E1); in the proof of Lemma 3.12 the cap
$(1-a_{21})/2$ should be $1 - a_{21}$ (LLL-E2); in Proposition A.4 the $\sup$ of display (A.2)
should be $\inf$ (LLL-E3). The last two concern proofs only; Theorem A holds as stated.

## How to check

From the root of the repository (see the main [README](../../../README.md#building) for the
toolchain and the dependency cache):

```sh
lake build ReactionDiffusionLib.Papers.LiuLiuLam.I.Thm1_3 \
  ReactionDiffusionLib.Papers.LiuLiuLam.I.Thm1_4 \
  ReactionDiffusionLib.Papers.LiuLiuLam.II.Thm1_3 \
  ReactionDiffusionLib.Papers.LiuLiuLam.II.Thm1_5 \
  ReactionDiffusionLib.Papers.LiuLiuLam.III.Thm1_2 \
  ReactionDiffusionLib.Papers.LiuLiuLam.III.ThmA \
  ReactionDiffusionLib.Papers.LiuLiuLam.III.ThmB \
  ReactionDiffusionLib.Papers.LiuLiuLam.III.ThmC
python3 scripts/axiom_audit.py
lake env leanchecker ReactionDiffusionLib.Papers.LiuLiuLam.III.ThmC
```

The axiom audit checks that every declaration depends only on `propext`, `Classical.choice` and
`Quot.sound`; `leanchecker` replays a module in the kernel (one module at a time). The Palomar
entry [`Palomar/LiuLiuLam`](../../../Palomar/LiuLiuLam) restates the eight theorems with the
definitions they use for Comparator.

The hypotheses of each theorem are satisfiable: for concrete parameters and data and the
classical solution given by the library's existence theorems, each theorem applies and gives
instances of its main conclusions (speed bounds and zone limits) on nonempty ranges. The witnesses are proved in
[`NonVacuity.lean`](NonVacuity.lean). Those for III, Theorems 1.2 and A take as a hypothesis the
condition $\hat c_{\mathrm{LLW}} \le 2\sqrt{1-a_{21}}$ of Theorem 1.2 at the chosen parameters (a
case of linear determinacy, III, Remark 1.3); the library does not prove linear determinacy.
