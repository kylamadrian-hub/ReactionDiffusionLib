# Foundations/ComPrinSuperSub

Comparison principles for one-dimensional parabolic equations

    w_t − a w_xx − b(t,x) w_x = f(t,x,w)

and for two-species competitive systems, stated for *generalized* sub- and supersolutions
(functions touched at every point from below, resp. above, by a `C^{2,1}` classical
sub/supersolution), on general open space-time domains. Namespace `ReactionDiffusionLib.Comparison`.

These are classical results (see K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion
Equations: Theory and Applications to Spatial Ecology and Evolutionary Biology*, Lecture Notes on
Mathematical Modelling in the Life Sciences, Springer, Cham, 2022, Chapters 1, 3 and 6); the proofs are written for this library. Everything is
proved from Mathlib, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Definitions: `C^{2,1}`, classical and generalized sub/supersolutions, coefficient hypotheses, gluing, moving domains | `HasC21`, `IsClassicalSub`, `IsGenSub`, `IsGenSuper`, `CoeffHyp`, `glueMin`, `glueMax` | `GenSuperSubDefs` |
| Classical sub/supersolutions are generalized ones | `isGenSub_of_isClassicalSub`, `isGenSuper_of_isClassicalSuper` | `C21FrechetDiff` |
| Min of generalized supersolutions, max of generalized subsolutions | `isGenSuper_min`, `isGenSub_max` | `MinMaxGenSuperSub` |
| Gluing two generalized super/subsolutions under strict edge conditions | `isGenSuper_glueMin`, `isGenSub_glueMax` | `GlueSuperSub` |
| Moving frame `y = x − s(t)` | `isGenSub_movingFrame_iff`, `isGenSuper_movingFrame_iff` | `MovingFrameGenSuperSub` |
| Touching lemma at a maximum | `touching_max` | `TouchingAtMax` |
| Comparison principle on a general open domain `D ⊆ {t > T₀}` | `genComparison` | `ComPrinGenSuperSub` |
| Comparison on the whole line, a moving strip, moving half-lines | `comparison_wholeLine`, `comparison_strip`, `comparison_rightHalf`, `comparison_leftHalf` | `ComPrinLineStripHalfLine` |
| Weak maximum principle on unbounded domains (growth `e^{k x²}`) | `weakMaxPrinciple_unbounded` | `WeakMaxPrinUnboundedDomain` |
| Systems: definitions of generalized sub/super pairs with diffusion | `IsGenSubD`, `IsGenSuperD`, `IsGenSubPair`, `IsGenSuperPair` | `CompSysGenSuperSubDefs` |
| Systems: min/max, gluing, classical pairs, with diffusion | `isGenSuperD_min`, `isGenSuperD_glueMin`, `isGenSuperPair_of_classical`, … | `CompSysMinMaxGlue` |
| Systems: touching with diffusion, barrier | `touching_maxD`, `compBarrier_ineq` | `CompSysTouchingBarrier` |
| Comparison principle for competitive systems | `compComparison` | `ComPrinCompSys` |
| Systems on the whole line, moving strips, moving half-lines | `compComparison_wholeLine`, `compComparison_strip`, `compComparison_rightHalf`, `compComparison_leftHalf` | `ComPrinCompSysDomains` |
| Reaction comparison, time shifts, positive parts | `IsGenSubD.of_reaction_le`, `IsGenSubD.sub_time`, `isGenSubD_max_zero` | `CompSysReactionShift` |
| Topology of the moving domains | `isOpen_openStrip`, `isCompact_closedStrip_inter`, … | `MovingDomainTopology` |
