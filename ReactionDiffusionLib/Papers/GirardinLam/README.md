# Girardin–Lam: invasion of open space by two competitors

Theorems 1.1, 1.2 and 1.3 of

> L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors: spreading properties of
> monostable two-species competition–diffusion systems*, Proc. London Math. Soc. (3) **119**
> (2019), no. 5, 1279–1335, [doi:10.1112/plms.12270](https://doi.org/10.1112/plms.12270),
> [arXiv:1803.00454](https://arxiv.org/abs/1803.00454).

Interactive figure: [the two fronts of Theorem 1.1](https://www.asc.ohio-state.edu/lam.184/paper/girardin-lam-interactive/fronts.html).

Theorem, proposition and lemma numbers are those of the published paper (the same as in
arXiv:1803.00454v5); page numbers in the Lean docstrings are those of arXiv:1803.00454v5.
Everything is proved in Lean from Mathlib and ReactionDiffusionLib, with the axioms `propext`,
`Classical.choice` and `Quot.sound` only; no result is assumed.

## The system

For $d, r \gt 0$ and $0 \lt a \lt 1 \lt b$, the Lotka–Volterra competition–diffusion system (1.1)

$$\partial_t u - \partial_{xx} u = u(1 - u - av), \qquad \partial_t v - d\,\partial_{xx} v = rv(1 - v - bu), \qquad t \gt 0,\ x \in \mathbb{R},$$

with initial data $u(0,\cdot) = u_0$, $v(0,\cdot) = v_0$. A solution is a bounded classical
solution: continuous on $[0,\infty) \times \mathbb{R}$, of class $C^{1,2}$ on
$(0,\infty) \times \mathbb{R}$, satisfying the equations pointwise there
(`ReactionDiffusionLib.Competition.IsLVClassicalSolution`). Further notation of the paper:

* $c_{\mathrm{LLW}}$, the minimal speed of the monotone traveling waves connecting $(1,0)$ to
  $(0,1)$; $2\sqrt{1-a} \le c_{\mathrm{LLW}} \le 2$ (the library proves $c_{\mathrm{LLW}} \lt 2$);
* $f(c) = c - \sqrt{c^2 - 4(1-a)} + 2\sqrt a$ on $[2\sqrt{1-a}, \infty)$, a decreasing bijection
  onto $(2\sqrt a, 2(\sqrt{1-a} + \sqrt a)]$, with inverse
  $f^{-1}(\tilde c) = \tilde c/2 - \sqrt a + 2(1-a)/(\tilde c - 2\sqrt a)$ (`fSpeed`, `fSpeedInv`);
* $c_{\mathrm{nlp}} = f^{-1}(2\sqrt{rd})$ (`cNlp`) and
  $\lambda_v(c) = \bigl(c - \sqrt{c^2 - 4rd}\bigr)/(2d)$ (`lambdaV`).

In Lean, $c_{\mathrm{LLW}}$ is not introduced as an object: each hypothesis or conclusion that
involves it is stated through the speeds of nonnegative traveling waves
(`ReactionDiffusionLib.IsLVTravelingWave` with $U, V \ge 0$), whose infimum it is. A limit
$\lim_{t\to\infty} \sup_{x \in A(t)} \lvert g(t,x)\rvert = 0$ is written
`∀ η > 0, ∀ᶠ t in atTop, ∀ x ∈ A(t), |g t x| ≤ η`.

## What is formalized

Let $u_0, v_0 \in C(\mathbb{R}, [0,1]) \setminus \lbrace 0\rbrace$, $u_0$ supported in a left
half-line and $v_0$ compactly supported (Theorem 1.1).

* **Theorem 1.1(1)** ($2\sqrt{rd} \lt 2$): $v \to 0$ uniformly on $x \ge 0$; $u \to 1$ on
  $0 \le x \lt (2-\varepsilon)t$; $u \to 0$ on $x \gt (2+\varepsilon)t$.
  `GirardinLam.thm1_1_i` · [Lean](Thm1_1_i.lean)
* **Theorem 1.1(2)** ($2 \lt 2\sqrt{rd} \lt f(c_{\mathrm{LLW}})$):
  $c_{\mathrm{nlp}} = \sqrt{rd} - \sqrt a + (1-a)/(\sqrt{rd} - \sqrt a) \in (c_{\mathrm{LLW}}, 2)$;
  $(u,v) \to (1,0)$ on $0 \le x \lt (c_{\mathrm{nlp}} - \varepsilon)t$, $(u,v) \to (0,1)$ on
  $(c_{\mathrm{nlp}} + \varepsilon)t \lt x \lt (2\sqrt{rd} - \varepsilon)t$, $(u,v) \to (0,0)$ on
  $x \gt (2\sqrt{rd} + \varepsilon)t$.
  `GirardinLam.thm1_1_ii` · [Lean](Thm1_1_ii.lean)
* **Theorem 1.1(3)** ($2\sqrt{rd} \ge f(c_{\mathrm{LLW}})$): the same three limits with
  $c_{\mathrm{LLW}}$ in place of $c_{\mathrm{nlp}}$.
  `GirardinLam.thm1_1_iii` · [Lean](Thm1_1_iii.lean)
* **Theorem 1.2** (necessary condition): let $c_1 \ge 2\sqrt{rd}$ and
  $c_2 \in [c_{\mathrm{LLW}}, c_1]$; if $u$ spreads at speed
  $c_2 = \sup\lbrace c \gt 0 : \sup_{0 \le x \le ct}(\lvert u - 1\rvert + \lvert v\rvert) \to 0\rbrace$
  and either $v(0,x)e^{\lambda_v(c_1)x}$ is bounded or $c_1$ is at least the spreading speed of $v$,
  then $f(c_2) \le c_1$. The data need only be continuous and $[0,1]$-valued.
  `GirardinLam.thm1_2` · [Lean](Thm1_2.lean)
* **Theorem 1.3** (generalized propagating terraces): for $c_1 \gt 2\sqrt{rd}$,
  $c_2 \in (c_{\mathrm{LLW}}, c_1)$ with $c_1 \gt f(c_2)$ there are data $u_0, v_0$ such that
  $(u,v) \to (1,0)$ on $x \lt (c_2 - \varepsilon)t$, $(u,v) \to (0,1)$ on
  $(c_2 + \varepsilon)t \lt x \lt (c_1 - \varepsilon)t$, $(u,v) \to (0,0)$ on
  $x \gt (c_1 + \varepsilon)t$, for every solution with these data.
  `GirardinLam.thm1_3` · [Lean](Thm1_3.lean)

Each Lean docstring quotes the printed statement and lists every encoding choice. The
differences from the printed statements (all equivalent reformulations or weaker hypotheses)
are: the treatment of $c_{\mathrm{LLW}}$ described above; in Theorem 1.1(2) the printed claims
"$c_{\mathrm{nlp}} = \dots \in (c_{\mathrm{LLW}}, 2)$" are part of the conclusion; Theorem 1.2
does not assume $u_0, v_0 \ne 0$; in Theorem 1.3 the data are asserted to be nonzero.

## Definitions

Paper-specific definitions (this folder): [`fSpeed`](FSpeed.lean), [`fSpeedInv`](FSpeedInv.lean),
[`cNlp`](CNlp.lean), [`lambdaV`](LambdaV.lean). Library definitions:
`ReactionDiffusionLib.Competition.IsC12On`, `ReactionDiffusionLib.Competition.IsLVClassicalSolution`
(folder `Competition/`), `ReactionDiffusionLib.IsLVTravelingWave`, `lvUStar`, `lvVStar` (folder
`LVTravelingWaves/`).

```lean
noncomputable def fSpeed (a c : ℝ) : ℝ :=
  c - Real.sqrt (c ^ 2 - 4 * (1 - a)) + 2 * Real.sqrt a
```

```lean
noncomputable def fSpeedInv (a c : ℝ) : ℝ :=
  c / 2 - Real.sqrt a + 2 * (1 - a) / (c - 2 * Real.sqrt a)
```

```lean
noncomputable def cNlp (d r a : ℝ) : ℝ :=
  fSpeedInv a (2 * Real.sqrt (r * d))
```

```lean
noncomputable def lambdaV (d r c : ℝ) : ℝ :=
  (c - Real.sqrt (c ^ 2 - 4 * r * d)) / (2 * d)
```

## Lean statements

The statements below are verbatim from the files of this folder, up to the proof (each proof is
a one-line call to the provider module `ReactionDiffusionLib.Proof.GirardinLam_*`).

```lean
theorem thm1_1_i {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd : 2 * Real.sqrt (r * d) < 2) :
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < (2 - ε) * t →
        |u t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x → |u t x| ≤ η)
```

```lean
theorem thm1_1_ii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 < 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) < 2 * (Real.sqrt (1 - a) + Real.sqrt a))
    (hNP : ∃ c' < cNlp d r a, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    cNlp d r a = Real.sqrt (r * d) - Real.sqrt a + (1 - a) / (Real.sqrt (r * d) - Real.sqrt a) ∧
      cNlp d r a < 2 ∧
      (∀ ε, 0 < ε → ε < cNlp d r a → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x →
        x < (cNlp d r a - ε) * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < (2 * Real.sqrt (r * d) - cNlp d r a) / 2 → ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, (cNlp d r a + ε) * t < x → x < (2 * Real.sqrt (r * d) - ε) * t →
        |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η)
```

```lean
theorem thm1_1_iii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d) ∨
      ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V → (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        cNlp d r a ≤ c') :
    (∀ c₀ > (0 : ℝ), (∃ c₁ > c₀, ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c₁ ≤ c') →
        ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' < c₀, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
          ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
          x < (2 * Real.sqrt (r * d) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η)
```

```lean
theorem thm1_2 {d r a b c₁ c₂ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) (hc₂₁ : c₂ ≤ c₁)
    (hc₂ : ∀ c'' > c₂, ∃ c' < c'', ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hspeed : IsLUB {c : ℝ | 0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x ≤ c * t →
      |u t x - 1| + |v t x| ≤ η} c₂)
    (hv : (∃ M : ℝ, ∀ x, |v 0 x * Real.exp (lambdaV d r c₁ * x)| ≤ M) ∨
      ∀ c' > c₁, ∃ c : ℝ, (0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t ≤ x →
        |v t x| ≤ η) ∧ c < c') :
    fSpeed a c₂ ≤ c₁
```

```lean
theorem thm1_3 {d r a b c₁ c₂ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) < c₁) (hc₂₁ : c₂ < c₁)
    (hc₂ : ∃ c' < c₂, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hf : fSpeed a c₂ < c₁) :
    ∃ u₀ v₀ : ℝ → ℝ, Continuous u₀ ∧ Continuous v₀ ∧
      (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1 ∧ v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧ u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
      ∀ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution d r a b u₀ v₀ u v →
        (∀ ε, 0 < ε → ε < c₂ → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < (c₂ - ε) * t →
          |u t x - 1| + |v t x| ≤ η) ∧
        (∀ ε, 0 < ε → ε < (c₁ - c₂) / 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
          (c₂ + ε) * t < x → x < (c₁ - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
        (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
          |u t x| + |v t x| ≤ η)
```

## Dependency graph

[![Dependency graph of the formalization](dependency_graph.png)](dependency_graph.svg)

Source: [`dependency_graph.tex`](dependency_graph.tex) (TikZ; PNG version
[`dependency_graph.png`](dependency_graph.png)). Blue: the theorems formalized and the paper's
results used as printed; orange: steps where the Lean proof follows a different route from the
paper; red: the replacement of Lemma 4.18; green: results of ReactionDiffusionLib (minimal speed
of Lotka–Volterra waves, $c_{\mathrm{LLW}} \lt 2$, KPP traveling waves, comparison principles,
Liouville theorems, parabolic estimates and compactness).

## Proof routes

The statements are the paper's; several proofs follow a different route. Propositions 1.4–1.6
are not formalized as printed: only what the theorems need is proved.

* **Theorem 1.1(1)** (`Internal/T1LowerBound.lean`, `Internal/HairTrigger.lean`,
  `Internal/MovingBump.lean`): exponential barriers, a hair-trigger cone and moving and
  stationary cosine bumps, then convergence on cones by compactness of translates and a
  Liouville theorem; the results of Lewis–Li–Weinberger and the Du–Lin steady state are not used.
* **Spreading at the minimal wave speed** (`Internal/SpreadingLower.lean`,
  `Internal/BoundaryProfile.lean`, `Internal/SpeedLowerSemicont.lean`): proved here, in place of
  the citation of Lewis–Li–Weinberger (2002) in §3.2, through a boundary profile on a half-line
  and the lower semicontinuity of the minimal speed in the parameters.
* **Continuity of the minimal speed** (`Internal/SpeedUpperSemicont.lean`,
  `Internal/RatioBounds.lean`): proved through ratio bounds for monotone waves, in place of the
  citation of Kan-on (1997), Lemma 4.2, in §4.1.4.
* **Proposition 1.5 / second limit of Theorem 1.1(2)–(3)** (`Internal/SecondLimit.lean`,
  `Internal/WaveSuperPair.lean`, `Internal/SlowTailDeltaWave.lean`): a wave of the perturbed
  system $F_\delta$ with a slow tail, used as a super-pair on a moving left half-line, with the
  order on its boundary from a KPP barrier and Proposition 3.1(1); the right part of the
  paper's super-solution (Lemmas 4.5, 4.10, 4.12, 4.14, 4.15) is not used.
* **Proposition 1.4 / Theorem 1.2** (`Internal/Thm12Core.lean`, `Internal/SpeedUpSub.lean`,
  `Internal/HatChi.lean`, `Internal/SineBump.lean`): the sub-solution of §4.5.1 is built on a
  moving right half-line and compared with $u$ by a scalar comparison with $v$ fixed; the left
  part $\alpha_L$ and Lemma 4.17 are not used. In the interface of Lemma 4.18 the profile
  $\underline{\chi_c}$ of §4.1.11 is replaced by $\hat\chi$, the traveling wave of
  $u_t - u_{xx} = u(k - u)$ at speed $\lambda(c) + k/\lambda(c)$, which decays at the rate
  $\lambda(c)$; see the [errata entry](../../../docs/ERRATA-AND-DEVIATIONS.md#girardinlam).
  Both cases of Theorem 1.2 are treated by the same argument.
* **Proposition 1.6 / Theorem 1.3** (`Internal/Thm13.lean`, `Internal/TerraceSub.lean`,
  `Internal/VInvasionTail.lean`, `Internal/UpperLimitBarrier.lean`): the initial data are the
  sub-solution of §4.3.2 at $t = 0$, so the super-solution of Proposition 1.6 and its items 1–3
  are not needed; in Lemma 4.11 and §4.3.2 the profile $\chi$ is the traveling wave of
  $u_t - u_{xx} = u(1 - a - u)$ (as in §4.3.5 and Proposition 1.6(4)).

## Errata

One erratum and one reading are recorded in
[`docs/ERRATA-AND-DEVIATIONS.md`](../../../docs/ERRATA-AND-DEVIATIONS.md#girardinlam):
Lemma 4.18 is false as printed (the profile $\underline{\chi_c}$ decays more slowly than the
lemma uses); it enters only the proof of Proposition 1.4, which is used only for Theorem 1.2.
The theorems hold as stated, and the Lean proof avoids the lemma as described above.
Another proof of Theorem 1.2 that avoids Proposition 1.4, by comparison with a scalar
Fisher–KPP equation in a shifting habitat, follows from Theorem 1.4 of Bouin–Lam–Wu
(arXiv:2610.26702); it is outlined in the same document and is not formalized.

## How to check

From the root of the repository (see the main [README](../../../README.md#building) for the
toolchain and the dependency cache):

```sh
lake build ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_i \
  ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_ii \
  ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_iii \
  ReactionDiffusionLib.Papers.GirardinLam.Thm1_2 \
  ReactionDiffusionLib.Papers.GirardinLam.Thm1_3
python3 scripts/axiom_audit.py
lake env leanchecker ReactionDiffusionLib.Papers.GirardinLam.Thm1_2
```

The axiom audit checks that every declaration depends only on `propext`, `Classical.choice` and
`Quot.sound`; `leanchecker` replays a module in the kernel (one module at a time). The Palomar
entry [`Palomar/GirardinLam`](../../../Palomar/GirardinLam) restates the five theorems with the
definitions they use for Comparator.

The hypotheses of each theorem are satisfiable: for concrete parameters (for Theorem 1.1(1),
$d = r = 1/4$, $a = 1/2$, $b = 2$, tent-shaped data) and the classical solution given by the
library's existence theorem, the theorem applies and gives its conclusion. The witnesses are
proved in [`NonVacuity.lean`](NonVacuity.lean).
