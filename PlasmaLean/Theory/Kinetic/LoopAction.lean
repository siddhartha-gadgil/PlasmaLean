/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The action of a family of closed orbits and the zero-mean identity

A Hamiltonian `h` with one degree of freedom `(χ, p)` depends on a parameter `u`. A family of
closed curves `s ↦ (χ u s, p u s)`, `s ∈ [0, 1]`, lies on the level sets `h = e u`, and at the
parameter `u₀` the curve is an orbit of the Hamiltonian field, traversed with speed `c`:
`∂χ/∂s = c ∂h/∂p`, `∂p/∂s = −c ∂h/∂χ` (so `dt = c ds`). The **action** is
`J u = ∫₀¹ p (∂χ/∂s) ds = ∮ p dχ`.

* `hasFDerivAt_action`: `J` is differentiable at `u₀` and
  `dJ · v = ∫₀¹ c (de · v − ∂h/∂u · v) ds = ∮ (de · v − ∂h/∂u · v) dt`.
  With `e` the energy this is `∂J/∂E = ∮ dt`, the period. With `e` constant in a label `λ` it
  is `∂J/∂λ = −∮ ∂h/∂λ dt`.
* `zero_mean`: the canonical slow-fast system on `(α, β, χ, p)` with Hamiltonian `H`, fast
  (frozen) field `(0, 0, ∂H/∂p, −∂H/∂χ)` and slow field `(−∂H/∂β, ∂H/∂α, 0, 0)`. For the
  function `I = J (α, β, H)` the derivative along the frozen field vanishes, and the derivative
  along the slow field has zero integral over every closed frozen orbit of the family.
* `zero_mean_time`, `exists_primitive`: the same in the time of a frozen orbit of period `τ`,
  in the form of the hypotheses `primitive` and `mean` of `PeriodAveraging.Segment`.
* `example_circle`, `example_shifted`: sanity examples (a family of circles; a logarithmic
  Hamiltonian whose centre depends on the labels, with nonzero forcing of zero mean).

## What is assumed

The family of closed orbits is an input: it is `C²` in `(u, s)` near `u₀` (`χ`) and `C¹` (`p`),
closed, and on the level sets for all `u` near `u₀`. The Hamilton equations are needed at `u₀`
only. No such family is constructed here for a magnetic field, and the action of this file is
`∮ p dχ` in canonical variables; it is not identified with the first-well action
`∫ √(2 (h − |B|)) dl` used elsewhere in the library. The canonical system is the form the
Littlejohn equations take in a vacuum field in coordinates `(α, β, χ)` with
`B = ∇α × ∇β = ∇χ` (compare `VacuumParallel.rate_reduced`); that change of coordinates is not
a Lean statement.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Kinetic.LoopAction
open Set Function MeasureTheory

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The action `∮ p dχ` of the closed curve `s ↦ (χ u s, p u s)`, `s ∈ [0, 1]`. -/
def action (χ p : P → ℝ → ℝ) (u : P) : ℝ :=
  ∫ s in (0 : ℝ)..1, p u s * deriv (χ u) s

/-- The curve `s ↦ (u, s)` has velocity `(0, 1)`. -/
theorem line_hasDerivAt (u : P) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (u, s)) ((0 : P), (1 : ℝ)) s :=
  (hasDerivAt_const s u).prodMk (hasDerivAt_id s)

/-- Derivative of a function of `(u, s)` in `s`. -/
theorem hasDerivAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : P × ℝ → E}
    {u : P} {s : ℝ} (h : DifferentiableAt ℝ X (u, s)) :
    HasDerivAt (fun s => X (u, s)) (fderiv ℝ X (u, s) (0, 1)) s :=
  h.hasFDerivAt.comp_hasDerivAt s (line_hasDerivAt u s)

/-- Derivative of a function of `(u, s)` in `u`. -/
theorem hasFDerivAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : P × ℝ → E}
    {u : P} {s : ℝ} (h : DifferentiableAt ℝ X (u, s)) :
    HasFDerivAt (fun u => X (u, s)) ((fderiv ℝ X (u, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)) u :=
  h.hasFDerivAt.comp u (hasFDerivAt_prodMk_left u s)

/-- **Derivative of the action of a family of closed orbits.** The curves
`s ↦ (χ u s, p u s)` are closed and lie on `h = e u` for `u` in an open set `U`; at `u₀` the
curve satisfies the Hamilton equations with speed `c`. Then the action is differentiable at
`u₀` with `dJ · v = ∫₀¹ c (de · v − ∂h/∂u · v) ds`. -/
theorem hasFDerivAt_action {χ p : P → ℝ → ℝ} {h : P × ℝ × ℝ → ℝ} {e : P → ℝ} {e' : P →L[ℝ] ℝ}
    {c : ℝ → ℝ} {U : Set P} {u₀ : P} (hU : IsOpen U) (hu : u₀ ∈ U)
    (hχ : ContDiffOn ℝ 2 (uncurry χ) (U ×ˢ univ)) (hp : ContDiffOn ℝ 1 (uncurry p) (U ×ˢ univ))
    (closedχ : ∀ u ∈ U, χ u 1 = χ u 0) (closedp : p u₀ 1 = p u₀ 0)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ h (u₀, χ u₀ s, p u₀ s))
    (he : HasFDerivAt e e' u₀)
    (level : ∀ u ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, h (u, χ u s, p u s) = e u)
    (tanχ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (χ u₀) (c s * fderiv ℝ h (u₀, χ u₀ s, p u₀ s) (0, 0, 1)) s)
    (tanp : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (p u₀) (-(c s * fderiv ℝ h (u₀, χ u₀ s, p u₀ s) (0, 1, 0))) s) :
    ∃ J' : P →L[ℝ] ℝ, HasFDerivAt (action χ p) J' u₀ ∧
      ∀ v, J' v = ∫ s in (0 : ℝ)..1,
        c s * (e' v - fderiv ℝ h (u₀, χ u₀ s, p u₀ s) (v, 0, 0)) := by
  set X : P × ℝ → ℝ := uncurry χ with hX
  set Y : P × ℝ → ℝ := uncurry p with hY
  set O : Set (P × ℝ) := U ×ˢ univ with hOdef
  have hO : IsOpen O := hU.prod isOpen_univ
  have mem : ∀ s : ℝ, (u₀, s) ∈ O := fun s => ⟨hu, mem_univ s⟩
  have line : Continuous (fun s : ℝ => (u₀, s)) := by fun_prop
  have dX : ∀ x ∈ O, DifferentiableAt ℝ X x := fun x hx =>
    (hχ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have dY : ∀ x ∈ O, DifferentiableAt ℝ Y x := fun x hx =>
    (hp.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have hDX : ContDiffOn ℝ 1 (fderiv ℝ X) O := hχ.fderiv_of_isOpen hO (by norm_num)
  have dDX : ∀ x ∈ O, DifferentiableAt ℝ (fderiv ℝ X) x := fun x hx =>
    (hDX.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have cDX : ContinuousOn (fderiv ℝ X) O := hDX.continuousOn
  have cDDX : ContinuousOn (fderiv ℝ (fderiv ℝ X)) O :=
    hDX.continuousOn_fderiv_of_isOpen hO le_rfl
  have cDY : ContinuousOn (fderiv ℝ Y) O := hp.continuousOn_fderiv_of_isOpen hO le_rfl
  have cY : ContinuousOn Y O := hp.continuousOn
  -- the integrand as a function on the product
  set g : P × ℝ → ℝ := fun x => Y x * fderiv ℝ X x (0, 1) with hg
  have gC : ContDiffOn ℝ 1 g O := hp.mul (hDX.clm_apply contDiffOn_const)
  have dg : ∀ x ∈ O, DifferentiableAt ℝ g x := fun x hx =>
    (gC.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have A := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun u s => g (u, s)) (hU.mem_nhds hu) (a := 0) (b := 1)
    (gC.mono (prod_mono subset_rfl (subset_univ _)))
  have eqJ : ∀ u ∈ U, action χ p u = ∫ s in (0 : ℝ)..1, g (u, s) := by
    intro u hu'
    refine intervalIntegral.integral_congr fun s _ => ?_
    have := (hasDerivAt_slice (dX (u, s) ⟨hu', mem_univ s⟩)).deriv
    change p u s * deriv (χ u) s = p u s * fderiv ℝ X (u, s) (0, 1)
    rw [← this]
    rfl
  refine ⟨_, A.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hu) eqJ), fun v => ?_⟩
  -- value of the derivative on `v`
  have gd : ∀ s : ℝ, fderiv ℝ (fun u => g (u, s)) u₀
      = (fderiv ℝ g (u₀, s)).comp (ContinuousLinearMap.inl ℝ P ℝ) := fun s =>
    (hasFDerivAt_slice (dg _ (mem s))).fderiv
  have cg : Continuous fun s : ℝ => fderiv ℝ g (u₀, s) :=
    (gC.continuousOn_fderiv_of_isOpen hO le_rfl).comp_continuous line mem
  have step1 : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun u => g (u, s)) u₀) v
      = ∫ s in (0 : ℝ)..1, fderiv ℝ g (u₀, s) (v, 0) := by
    have hint : IntervalIntegrable (fun s : ℝ => fderiv ℝ (fun u => g (u, s)) u₀) volume 0 1 := by
      simp_rw [gd]
      exact (cg.clm_comp continuous_const).intervalIntegrable _ _
    have := (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.apply_apply] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [gd]
  -- the six functions of `s`
  have cq : Continuous fun s : ℝ => Y (u₀, s) := cY.comp_continuous line mem
  have cfX : ∀ a : P × ℝ, Continuous fun s : ℝ => fderiv ℝ X (u₀, s) a := fun a =>
    (cDX.comp_continuous line mem).clm_apply continuous_const
  have cfY : ∀ a : P × ℝ, Continuous fun s : ℝ => fderiv ℝ Y (u₀, s) a := fun a =>
    (cDY.comp_continuous line mem).clm_apply continuous_const
  have cfXX : ∀ a b : P × ℝ, Continuous fun s : ℝ => fderiv ℝ (fderiv ℝ X) (u₀, s) a b :=
    fun a b => ((cDDX.comp_continuous line mem).clm_apply continuous_const).clm_apply
      continuous_const
  have formula : ∀ s : ℝ, fderiv ℝ g (u₀, s) (v, 0)
      = Y (u₀, s) * fderiv ℝ (fderiv ℝ X) (u₀, s) (0, 1) (v, 0)
        + fderiv ℝ X (u₀, s) (0, 1) * fderiv ℝ Y (u₀, s) (v, 0) := by
    intro s
    have hW : HasFDerivAt (fun x => fderiv ℝ X x ((0 : P), (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : P), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ X) (u₀, s))) (u₀, s) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : P), (1 : ℝ))).hasFDerivAt.comp _
        (dDX _ (mem s)).hasFDerivAt
    have this : fderiv ℝ g (u₀, s)
        = Y (u₀, s) • (ContinuousLinearMap.apply ℝ ℝ ((0 : P), (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ X) (u₀, s))
          + fderiv ℝ X (u₀, s) (0, 1) • fderiv ℝ Y (u₀, s) :=
      ((dY _ (mem s)).hasFDerivAt.mul hW).fderiv
    rw [this]
    have sym := (hχ.contDiffAt (hO.mem_nhds (mem s))).isSymmSndFDerivAt (by simp)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    rw [sym (v, 0) (0, 1)]
  -- integration by parts
  have ibp : ∫ s in (0 : ℝ)..1, Y (u₀, s) * fderiv ℝ (fderiv ℝ X) (u₀, s) (0, 1) (v, 0)
      = -∫ s in (0 : ℝ)..1, fderiv ℝ Y (u₀, s) (0, 1) * fderiv ℝ X (u₀, s) (v, 0) := by
    have hq : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Y (u₀, s)) (fderiv ℝ Y (u₀, s) (0, 1)) s := fun s _ =>
      hasDerivAt_slice (dY _ (mem s))
    have hw : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => fderiv ℝ X (u₀, s) (v, 0))
        (fderiv ℝ (fderiv ℝ X) (u₀, s) (0, 1) (v, 0)) s := fun s _ => by
      have h1 := hasDerivAt_slice (dDX _ (mem s))
      exact ((ContinuousLinearMap.apply ℝ ℝ ((v, 0) : P × ℝ)).hasFDerivAt.comp_hasDerivAt s h1)
    have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hq hw
      ((cfY (0, 1)).intervalIntegrable _ _) ((cfXX (0, 1) (v, 0)).intervalIntegrable _ _)
    have b1 : Y (u₀, 1) = Y (u₀, 0) := closedp
    have b2 : fderiv ℝ X (u₀, 1) (v, 0) = fderiv ℝ X (u₀, 0) (v, 0) := by
      have e1 := (hasFDerivAt_slice (dX _ (mem 1))).fderiv
      have e0 := (hasFDerivAt_slice (dX _ (mem 0))).fderiv
      have : (fun u => X (u, 1)) =ᶠ[nhds u₀] fun u => X (u, 0) :=
        Filter.eventually_of_mem (hU.mem_nhds hu) closedχ
      have := congrArg (fun L : P →L[ℝ] ℝ => L v) (e1.symm.trans (this.fderiv_eq.trans e0))
      simpa using this
    rw [key, b1, b2]
    ring
  -- the Hamilton equations and the level condition
  have point : ∀ s ∈ Icc (0 : ℝ) 1,
      fderiv ℝ X (u₀, s) (0, 1) * fderiv ℝ Y (u₀, s) (v, 0)
        - fderiv ℝ Y (u₀, s) (0, 1) * fderiv ℝ X (u₀, s) (v, 0)
      = c s * (e' v - fderiv ℝ h (u₀, χ u₀ s, p u₀ s) (v, 0, 0)) := by
    intro s hs
    have t1 : fderiv ℝ X (u₀, s) (0, 1) = c s * fderiv ℝ h (u₀, χ u₀ s, p u₀ s) (0, 0, 1) :=
      (hasDerivAt_slice (dX _ (mem s))).unique (tanχ s hs)
    have t2 : fderiv ℝ Y (u₀, s) (0, 1)
        = -(c s * fderiv ℝ h (u₀, χ u₀ s, p u₀ s) (0, 1, 0)) :=
      (hasDerivAt_slice (dY _ (mem s))).unique (tanp s hs)
    have inner : HasFDerivAt (fun u => (u, X (u, s), Y (u, s)))
        ((ContinuousLinearMap.id ℝ P).prod
          (((fderiv ℝ X (u₀, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)).prod
            ((fderiv ℝ Y (u₀, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)))) u₀ :=
      (hasFDerivAt_id u₀).prodMk
        ((hasFDerivAt_slice (dX _ (mem s))).prodMk (hasFDerivAt_slice (dY _ (mem s))))
    have comp := (hh s hs).hasFDerivAt.comp u₀ inner
    have eqe : (h ∘ fun u => (u, X (u, s), Y (u, s))) =ᶠ[nhds u₀] e :=
      Filter.eventually_of_mem (hU.mem_nhds hu) fun u hu' => level u hu' s hs
    have lev := congrArg (fun L : P →L[ℝ] ℝ => L v)
      ((comp.congr_of_eventuallyEq eqe.symm).unique he)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply] at lev
    have split : ((v, fderiv ℝ X (u₀, s) (v, 0), fderiv ℝ Y (u₀, s) (v, 0)) : P × ℝ × ℝ)
        = (v, 0, 0) + fderiv ℝ X (u₀, s) (v, 0) • ((0 : P), (1 : ℝ), (0 : ℝ))
          + fderiv ℝ Y (u₀, s) (v, 0) • ((0 : P), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [split, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at lev
    rw [t1, t2, ← lev]
    ring
  rw [step1]
  calc ∫ s in (0 : ℝ)..1, fderiv ℝ g (u₀, s) (v, 0)
      = (∫ s in (0 : ℝ)..1, Y (u₀, s) * fderiv ℝ (fderiv ℝ X) (u₀, s) (0, 1) (v, 0))
        + ∫ s in (0 : ℝ)..1, fderiv ℝ X (u₀, s) (0, 1) * fderiv ℝ Y (u₀, s) (v, 0) := by
        simp_rw [formula]
        exact intervalIntegral.integral_add
          ((cq.mul (cfXX (0, 1) (v, 0))).intervalIntegrable _ _)
          (((cfX (0, 1)).mul (cfY (v, 0))).intervalIntegrable _ _)
    _ = ∫ s in (0 : ℝ)..1, (fderiv ℝ X (u₀, s) (0, 1) * fderiv ℝ Y (u₀, s) (v, 0)
          - fderiv ℝ Y (u₀, s) (0, 1) * fderiv ℝ X (u₀, s) (v, 0)) := by
        rw [ibp, intervalIntegral.integral_sub
          (f := fun s => fderiv ℝ X (u₀, s) (0, 1) * fderiv ℝ Y (u₀, s) (v, 0))
          (g := fun s => fderiv ℝ Y (u₀, s) (0, 1) * fderiv ℝ X (u₀, s) (v, 0))
          (((cfX (0, 1)).mul (cfY (v, 0))).intervalIntegrable _ _)
          (((cfY (0, 1)).mul (cfX (v, 0))).intervalIntegrable _ _)]
        ring
    _ = _ := intervalIntegral.integral_congr fun s hs => point s (by simpa using hs)

/-! ### The canonical slow-fast system -/

/-- Phase space of the canonical system: the labels `(α, β)` and the pair `(χ, p)`. -/
abbrev Phase : Type := (ℝ × ℝ) × (ℝ × ℝ)

/-- The frozen (fast) field `(0, 0, ∂H/∂p, −∂H/∂χ)`. -/
def frozen (H : Phase → ℝ) (x : Phase) : Phase :=
  ((0, 0), (fderiv ℝ H x ((0, 0), (0, 1)), -fderiv ℝ H x ((0, 0), (1, 0))))

/-- The slow field `(−∂H/∂β, ∂H/∂α, 0, 0)`; the drift is `(1/q)` times it. -/
def slow (H : Phase → ℝ) (x : Phase) : Phase :=
  ((-fderiv ℝ H x ((0, 1), (0, 0)), fderiv ℝ H x ((1, 0), (0, 0))), (0, 0))

/-- The function `J (α, β, H)` on phase space, for a function `J` of labels and energy. -/
def invariant (J : ℝ × ℝ × ℝ → ℝ) (H : Phase → ℝ) (x : Phase) : ℝ :=
  J (x.1.1, x.1.2, H x)

/-- The derivative of `invariant J H` at `x`, for `J' = dJ`. -/
def dInvariant (J' : ℝ × ℝ × ℝ →L[ℝ] ℝ) (H : Phase → ℝ) (x : Phase) : Phase →L[ℝ] ℝ :=
  J'.comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
      (fderiv ℝ H x)))

/-- The closed curve of the family in phase space, with labels `(u.1, u.2.1)`. -/
def loop (χ p : ℝ × ℝ × ℝ → ℝ → ℝ) (u : ℝ × ℝ × ℝ) (s : ℝ) : Phase :=
  ((u.1, u.2.1), (χ u s, p u s))

theorem hasFDerivAt_invariant {J : ℝ × ℝ × ℝ → ℝ} {J' : ℝ × ℝ × ℝ →L[ℝ] ℝ} {H : Phase → ℝ}
    {x : Phase} (hJ : HasFDerivAt J J' (x.1.1, x.1.2, H x)) (hH : DifferentiableAt ℝ H x) :
    HasFDerivAt (invariant J H) (dInvariant J' H x) x := by
  have h1 : HasFDerivAt (fun x : Phase => x.1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Phase => x.1.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).hasFDerivAt
  exact hJ.comp x (h1.prodMk (h2.prodMk hH.hasFDerivAt))

/-- `H` is invariant under the frozen field. -/
theorem fderiv_frozen (H : Phase → ℝ) (x : Phase) : fderiv ℝ H x (frozen H x) = 0 := by
  have split : frozen H x = fderiv ℝ H x ((0, 0), (0, 1)) • (((0, 0), (1, 0)) : Phase)
      + (-fderiv ℝ H x ((0, 0), (1, 0))) • (((0, 0), (0, 1)) : Phase) := by
    ext <;> simp [frozen]
  rw [split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- `H` is invariant under the slow field. -/
theorem fderiv_slow (H : Phase → ℝ) (x : Phase) : fderiv ℝ H x (slow H x) = 0 := by
  have split : slow H x = (-fderiv ℝ H x ((0, 1), (0, 0))) • (((1, 0), (0, 0)) : Phase)
      + fderiv ℝ H x ((1, 0), (0, 0)) • (((0, 1), (0, 0)) : Phase) := by
    ext <;> simp [slow]
  rw [split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **`J (α, β, H)` is invariant under the frozen field**, for every `J`. -/
theorem dInvariant_frozen (J' : ℝ × ℝ × ℝ →L[ℝ] ℝ) (H : Phase → ℝ) (x : Phase) :
    dInvariant J' H x (frozen H x) = 0 := by
  have : dInvariant J' H x (frozen H x) = J' (0, 0, fderiv ℝ H x (frozen H x)) := by
    simp [dInvariant, frozen]
  rw [this, fderiv_frozen]
  exact map_zero J'

/-- The derivative of `J (α, β, H)` along the slow field is the bracket of `J` and `H` in the
labels. -/
theorem dInvariant_slow (J' : ℝ × ℝ × ℝ →L[ℝ] ℝ) (H : Phase → ℝ) (x : Phase) :
    dInvariant J' H x (slow H x)
      = -fderiv ℝ H x ((0, 1), (0, 0)) * J' (1, 0, 0)
        + fderiv ℝ H x ((1, 0), (0, 0)) * J' (0, 1, 0) := by
  have e1 : dInvariant J' H x (slow H x)
      = J' (-fderiv ℝ H x ((0, 1), (0, 0)), fderiv ℝ H x ((1, 0), (0, 0)),
          fderiv ℝ H x (slow H x)) := by
    simp [dInvariant, slow]
  have split : ((-fderiv ℝ H x ((0, 1), (0, 0)), fderiv ℝ H x ((1, 0), (0, 0)), (0 : ℝ))
        : ℝ × ℝ × ℝ)
      = (-fderiv ℝ H x ((0, 1), (0, 0))) • ((1, 0, 0) : ℝ × ℝ × ℝ)
        + fderiv ℝ H x ((1, 0), (0, 0)) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  rw [e1, fderiv_slow, split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **The zero-mean identity.** A family of closed curves `loop χ p u`, `u = (α, β, E)`, lies on
the levels `H = E`, and at `u₀` the curve is an orbit of the frozen field with speed `c`
(`dt = c ds`). Then the action `J = ∮ p dχ` is differentiable at `u₀`, `∂J/∂E` is the period
`∫ c`, the function `J (α, β, H)` is differentiable on the orbit, and its derivative along the
slow field has zero integral over the orbit. (Its derivative along the frozen field vanishes
identically: `dInvariant_frozen`.) -/
theorem zero_mean {χ p : ℝ × ℝ × ℝ → ℝ → ℝ} {H : Phase → ℝ} {c : ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {u₀ : ℝ × ℝ × ℝ} (hU : IsOpen U) (hu : u₀ ∈ U)
    (hχ : ContDiffOn ℝ 2 (uncurry χ) (U ×ˢ univ)) (hp : ContDiffOn ℝ 1 (uncurry p) (U ×ˢ univ))
    (closedχ : ∀ u ∈ U, χ u 1 = χ u 0) (closedp : p u₀ 1 = p u₀ 0)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 H (loop χ p u₀ s))
    (level : ∀ u ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, H (loop χ p u s) = u.2.2)
    (hc : ContinuousOn c (Icc 0 1))
    (tanχ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (χ u₀) (c s * fderiv ℝ H (loop χ p u₀ s) ((0, 0), (0, 1))) s)
    (tanp : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (p u₀) (-(c s * fderiv ℝ H (loop χ p u₀ s) ((0, 0), (1, 0)))) s) :
    ∃ J' : ℝ × ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (action χ p) J' u₀ ∧
      J' (0, 0, 1) = ∫ s in (0 : ℝ)..1, c s ∧
      J' (1, 0, 0) = -∫ s in (0 : ℝ)..1, c s * fderiv ℝ H (loop χ p u₀ s) ((1, 0), (0, 0)) ∧
      J' (0, 1, 0) = -∫ s in (0 : ℝ)..1, c s * fderiv ℝ H (loop χ p u₀ s) ((0, 1), (0, 0)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (invariant (action χ p) H)
        (dInvariant J' H (loop χ p u₀ s)) (loop χ p u₀ s)) ∧
      ∫ s in (0 : ℝ)..1, c s * dInvariant J' H (loop χ p u₀ s) (slow H (loop χ p u₀ s)) = 0 := by
  -- the Hamiltonian as a function of the parameter and the pair
  set Λ : (ℝ × ℝ × ℝ) × ℝ × ℝ →L[ℝ] Phase :=
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) with hΛ
  have Λloop : ∀ u s, Λ (u, χ u s, p u s) = loop χ p u s := fun u s => rfl
  have dh : ∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => H (Λ x))
      ((fderiv ℝ H (loop χ p u₀ s)).comp Λ) (u₀, χ u₀ s, p u₀ s) := fun s hs =>
    HasFDerivAt.comp (u₀, χ u₀ s, p u₀ s)
      (by rw [Λloop]; exact ((hH s hs).differentiableAt one_ne_zero).hasFDerivAt) Λ.hasFDerivAt
  have he : HasFDerivAt (fun u : ℝ × ℝ × ℝ => u.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) u₀ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  obtain ⟨J', hJ, val⟩ := hasFDerivAt_action (h := fun x => H (Λ x)) (c := c) hU hu hχ hp
    closedχ closedp (fun s hs => (dh s hs).differentiableAt) he
    (fun u hu' s hs => level u hu' s hs)
    (fun s hs => by rw [(dh s hs).fderiv]; exact tanχ s hs)
    (fun s hs => by rw [(dh s hs).fderiv]; exact tanp s hs)
  -- continuity along the orbit
  have cloop : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (loop χ p u₀) s := fun s hs =>
    (continuousAt_const).prodMk ((tanχ s hs).continuousAt.prodMk (tanp s hs).continuousAt)
  have cH : ∀ w : Phase, ContinuousOn (fun s => c s * fderiv ℝ H (loop χ p u₀ s) w) (Icc 0 1) :=
    fun w => hc.mul fun s hs =>
      (((hH s hs).continuousAt_fderiv (by norm_num)).comp (cloop s hs)).continuousWithinAt.clm_apply
        continuousWithinAt_const
  have iH : ∀ w : Phase,
      IntervalIntegrable (fun s => c s * fderiv ℝ H (loop χ p u₀ s) w) volume 0 1 := fun w =>
    (cH w).intervalIntegrable_of_Icc zero_le_one
  have vE : J' (0, 0, 1) = ∫ s in (0 : ℝ)..1, c s := by
    rw [val]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa using hs
    have z : Λ ((0, 0, 1), 0, 0) = 0 := by ext <;> simp [hΛ]
    simp [(dh s hs').fderiv, z]
  have vα : J' (1, 0, 0)
      = -∫ s in (0 : ℝ)..1, c s * fderiv ℝ H (loop χ p u₀ s) ((1, 0), (0, 0)) := by
    rw [val, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa using hs
    have z : Λ ((1, 0, 0), 0, 0) = ((1, 0), (0, 0)) := by ext <;> simp [hΛ]
    simp [(dh s hs').fderiv, z]
  have vβ : J' (0, 1, 0)
      = -∫ s in (0 : ℝ)..1, c s * fderiv ℝ H (loop χ p u₀ s) ((0, 1), (0, 0)) := by
    rw [val, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa using hs
    have z : Λ ((0, 1, 0), 0, 0) = ((0, 1), (0, 0)) := by ext <;> simp [hΛ]
    simp [(dh s hs').fderiv, z]
  refine ⟨J', hJ, vE, vα, vβ, fun s hs => ?_, ?_⟩
  · refine hasFDerivAt_invariant ?_ ((hH s hs).differentiableAt one_ne_zero)
    have : ((loop χ p u₀ s).1.1, (loop χ p u₀ s).1.2, H (loop χ p u₀ s)) = u₀ := by
      rw [level u₀ hu s hs]
      rfl
    rw [this]
    exact hJ
  · simp_rw [dInvariant_slow]
    have e1 : ∀ s : ℝ, c s * (-fderiv ℝ H (loop χ p u₀ s) ((0, 1), (0, 0)) * J' (1, 0, 0)
          + fderiv ℝ H (loop χ p u₀ s) ((1, 0), (0, 0)) * J' (0, 1, 0))
        = (-J' (1, 0, 0)) * (c s * fderiv ℝ H (loop χ p u₀ s) ((0, 1), (0, 0)))
          + J' (0, 1, 0) * (c s * fderiv ℝ H (loop χ p u₀ s) ((1, 0), (0, 0))) := fun s => by
      ring
    simp_rw [e1]
    rw [intervalIntegral.integral_add ((iH _).const_mul _) ((iH _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, vα, vβ]
    ring

/-- A function with zero integral over `[a, a + τ]` in the variable `a + τ s`, `s ∈ [0, 1]`. -/
theorem integral_period {f : ℝ → ℝ} {a τ : ℝ} (hτ : τ ≠ 0)
    (h : ∫ s in (0 : ℝ)..1, τ * f (a + τ * s) = 0) : ∫ t in a..(a + τ), f t = 0 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul (fun t => f t) hτ a] at h
  simpa [hτ] using h

/-- **The zero-mean identity in the time of a frozen orbit.** If `x` is a frozen orbit with
`x (a + τ s) = loop χ p u₀ s` for `s ∈ [0, 1]` (period `τ`, constant speed `c = τ`), the
derivative of `J (α, β, H)` along the slow field has zero integral over the period. -/
theorem zero_mean_time {χ p : ℝ × ℝ × ℝ → ℝ → ℝ} {H : Phase → ℝ} {a τ : ℝ} {x : ℝ → Phase}
    {U : Set (ℝ × ℝ × ℝ)} {u₀ : ℝ × ℝ × ℝ} (hU : IsOpen U) (hu : u₀ ∈ U) (hτ : τ ≠ 0)
    (hχ : ContDiffOn ℝ 2 (uncurry χ) (U ×ˢ univ)) (hp : ContDiffOn ℝ 1 (uncurry p) (U ×ˢ univ))
    (closedχ : ∀ u ∈ U, χ u 1 = χ u 0) (closedp : p u₀ 1 = p u₀ 0)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 H (loop χ p u₀ s))
    (level : ∀ u ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, H (loop χ p u s) = u.2.2)
    (tanχ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (χ u₀) (τ * fderiv ℝ H (loop χ p u₀ s) ((0, 0), (0, 1))) s)
    (tanp : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (p u₀) (-(τ * fderiv ℝ H (loop χ p u₀ s) ((0, 0), (1, 0)))) s)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, x (a + τ * s) = loop χ p u₀ s) :
    ∃ J' : ℝ × ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (action χ p) J' u₀ ∧ J' (0, 0, 1) = τ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasFDerivAt (invariant (action χ p) H)
        (dInvariant J' H (x (a + τ * s))) (x (a + τ * s))) ∧
      ∫ t in a..(a + τ), dInvariant J' H (x t) (slow H (x t)) = 0 := by
  obtain ⟨J', hJ, vE, -, -, dI, mean⟩ := zero_mean (c := fun _ => τ) hU hu hχ hp closedχ closedp
    hH level continuousOn_const tanχ tanp
  refine ⟨J', hJ, by simpa using vE, fun s hs => by rw [hx s hs]; exact dI s hs, ?_⟩
  refine integral_period (f := fun t => dInvariant J' H (x t) (slow H (x t))) hτ ?_
  refine Eq.trans (intervalIntegral.integral_congr fun s hs => ?_) mean
  have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa using hs
  simp only [hx s hs']

/-- A continuous forcing with zero integral over `[a, b]` has a primitive with equal values at
the two ends: the hypotheses `primitive` and `mean` of `PeriodAveraging.Segment`. -/
theorem exists_primitive {φ : ℝ → ℝ} {a b : ℝ} (hφ : Continuous φ)
    (h : ∫ t in a..b, φ t = 0) : ∃ Ψ : ℝ → ℝ, (∀ t, HasDerivAt Ψ (φ t) t) ∧ Ψ b = Ψ a :=
  ⟨fun t => ∫ r in a..t, φ r,
    fun t => intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      hφ.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt,
    by simp [h]⟩

/-! ### Sanity examples -/

theorem hasDerivAt_cos_lin (ω s : ℝ) :
    HasDerivAt (fun s => Real.cos (ω * s)) (-(ω * Real.sin (ω * s))) s := by
  have := (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
  convert this using 1
  · rfl
  · ring

theorem hasDerivAt_sin_lin (ω s : ℝ) :
    HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * s)) s := by
  have := (Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
  convert this using 1
  · rfl
  · ring

/-- The harmonic Hamiltonian `(χ² + p²)/2`, as a function of a parameter (unused) and the
pair. -/
def circleH (x : ℝ × ℝ × ℝ) : ℝ := 1 / 2 * (x.2.1 * x.2.1 + x.2.2 * x.2.2)

theorem fderiv_circleH (x w : ℝ × ℝ × ℝ) :
    fderiv ℝ circleH x w = x.2.1 * w.2.1 + x.2.2 * w.2.2 := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hd : HasFDerivAt circleH ((1 / 2 : ℝ) •
      ((x.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          + x.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        + (x.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          + x.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x :=
    ((h1.mul h1).add (h2.mul h2)).const_mul (1 / 2)
  rw [hd.fderiv]
  simp
  ring

/-- **Sanity example for `hasFDerivAt_action`.** The circles of radius `r` are the orbits of
`(χ² + p²)/2` at energy `r²/2`, with `dt = 2π ds`. The theorem gives `dJ/dr = 2π r`, the
derivative of the area `π r²`. -/
theorem example_circle (r : ℝ) :
    ∃ J' : ℝ →L[ℝ] ℝ, HasFDerivAt (action (fun r s => r * Real.cos (2 * Real.pi * s))
        (fun r s => -(r * Real.sin (2 * Real.pi * s)))) J' r ∧ J' 1 = 2 * Real.pi * r := by
  have he : HasFDerivAt (fun r : ℝ => 1 / 2 * (r * r))
      ((1 / 2 : ℝ) • (r • ContinuousLinearMap.id ℝ ℝ + r • ContinuousLinearMap.id ℝ ℝ)) r :=
    ((hasFDerivAt_id r).mul (hasFDerivAt_id r)).const_mul (1 / 2)
  have cχ : ContDiff ℝ 2 fun x : ℝ × ℝ => x.1 * Real.cos (2 * Real.pi * x.2) := by fun_prop
  have cp : ContDiff ℝ 1 fun x : ℝ × ℝ => -(x.1 * Real.sin (2 * Real.pi * x.2)) := by fun_prop
  obtain ⟨J', hJ, val⟩ := hasFDerivAt_action (χ := fun r s => r * Real.cos (2 * Real.pi * s))
    (p := fun r s => -(r * Real.sin (2 * Real.pi * s))) (h := circleH)
    (c := fun _ => 2 * Real.pi) (u₀ := r) isOpen_univ (mem_univ r) cχ.contDiffOn cp.contDiffOn
    (fun u _ => by simp) (by simp)
    (fun s _ => by unfold circleH; fun_prop) he
    (fun u _ s _ => by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      simp only [circleH]
      linear_combination (u * u / 2) * this)
    (fun s _ => by
      rw [fderiv_circleH]
      convert (hasDerivAt_cos_lin (2 * Real.pi) s).const_mul r using 1
      simp
      ring)
    (fun s _ => by
      rw [fderiv_circleH]
      convert ((hasDerivAt_sin_lin (2 * Real.pi) s).const_mul r).neg using 1
      simp
      ring)
  refine ⟨J', hJ, ?_⟩
  rw [val]
  simp [fderiv_circleH]
  ring

/-- A Hamiltonian whose centre is the label: `½ log ((χ − α)² + (p − β)²)`. -/
def shiftedH (x : Phase) : ℝ :=
  1 / 2 * Real.log ((x.2.1 - x.1.1) * (x.2.1 - x.1.1) + (x.2.2 - x.1.2) * (x.2.2 - x.1.2))

/-- The circles of radius `exp E` about the label. -/
def shiftedχ (u : ℝ × ℝ × ℝ) (s : ℝ) : ℝ := u.1 + Real.exp u.2.2 * Real.cos (2 * Real.pi * s)

/-- The circles of radius `exp E` about the label. -/
def shiftedp (u : ℝ × ℝ × ℝ) (s : ℝ) : ℝ := u.2.1 - Real.exp u.2.2 * Real.sin (2 * Real.pi * s)

theorem shifted_radius (u : ℝ × ℝ × ℝ) (s : ℝ) :
    (shiftedχ u s - u.1) * (shiftedχ u s - u.1) + (shiftedp u s - u.2.1) * (shiftedp u s - u.2.1)
      = Real.exp u.2.2 ^ 2 := by
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  simp only [shiftedχ, shiftedp]
  linear_combination (Real.exp u.2.2 ^ 2) * this

theorem hasFDerivAt_shiftedH {x : Phase}
    (hx : (x.2.1 - x.1.1) * (x.2.1 - x.1.1) + (x.2.2 - x.1.2) * (x.2.2 - x.1.2) ≠ 0) :
    DifferentiableAt ℝ shiftedH x ∧ ∀ w : Phase, fderiv ℝ shiftedH x w
      = ((x.2.1 - x.1.1) * (w.2.1 - w.1.1) + (x.2.2 - x.1.2) * (w.2.2 - w.1.2))
        / ((x.2.1 - x.1.1) * (x.2.1 - x.1.1) + (x.2.2 - x.1.2) * (x.2.2 - x.1.2)) := by
  set L1 : Phase →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
      - (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) with hL1
  set L2 : Phase →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
      - (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) with hL2
  have h1 : HasFDerivAt (fun x : Phase => x.2.1 - x.1.1) L1 x := L1.hasFDerivAt
  have h2 : HasFDerivAt (fun x : Phase => x.2.2 - x.1.2) L2 x := L2.hasFDerivAt
  have hd : HasFDerivAt shiftedH ((1 / 2 : ℝ) •
      (((x.2.1 - x.1.1) * (x.2.1 - x.1.1) + (x.2.2 - x.1.2) * (x.2.2 - x.1.2))⁻¹ •
        (((x.2.1 - x.1.1) • L1 + (x.2.1 - x.1.1) • L1)
          + ((x.2.2 - x.1.2) • L2 + (x.2.2 - x.1.2) • L2)))) x :=
    (((h1.mul h1).add (h2.mul h2)).log hx).const_mul (1 / 2)
  refine ⟨hd.differentiableAt, fun w => ?_⟩
  rw [hd.fderiv]
  simp [hL1, hL2]
  field_simp
  ring

/-- **Sanity example for `zero_mean`.** For `½ log ((χ − α)² + (p − β)²)` the orbits are the
circles of radius `exp E` about the label `(α, β)`, with `dt = 2π exp (2E) ds`. The hypotheses
of `zero_mean` hold at every `u₀`, the period is `2π exp (2E)`, and the forcing has zero mean
although the slow field does not vanish (`∂H/∂α = −exp (−E)` at `s = 0`). -/
theorem example_shifted (u₀ : ℝ × ℝ × ℝ) :
    ∃ J' : ℝ × ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (action shiftedχ shiftedp) J' u₀ ∧
      J' (0, 0, 1) = 2 * Real.pi * Real.exp u₀.2.2 ^ 2 ∧
      fderiv ℝ shiftedH (loop shiftedχ shiftedp u₀ 0) ((1, 0), (0, 0))
        = -(Real.exp u₀.2.2)⁻¹ ∧
      ∫ s in (0 : ℝ)..1, 2 * Real.pi * Real.exp u₀.2.2 ^ 2
        * dInvariant J' shiftedH (loop shiftedχ shiftedp u₀ s)
            (slow shiftedH (loop shiftedχ shiftedp u₀ s)) = 0 := by
  have ne : ∀ (u : ℝ × ℝ × ℝ) (s : ℝ),
      ((loop shiftedχ shiftedp u s).2.1 - (loop shiftedχ shiftedp u s).1.1)
          * ((loop shiftedχ shiftedp u s).2.1 - (loop shiftedχ shiftedp u s).1.1)
        + ((loop shiftedχ shiftedp u s).2.2 - (loop shiftedχ shiftedp u s).1.2)
          * ((loop shiftedχ shiftedp u s).2.2 - (loop shiftedχ shiftedp u s).1.2) ≠ 0 := by
    intro u s
    have := shifted_radius u s
    simp only [loop]
    rw [this]
    positivity
  have fd := fun (u : ℝ × ℝ × ℝ) (s : ℝ) => (hasFDerivAt_shiftedH (ne u s)).2
  have cχ : ContDiff ℝ 2 (uncurry shiftedχ) := by
    change ContDiff ℝ 2 fun x : (ℝ × ℝ × ℝ) × ℝ =>
      x.1.1 + Real.exp x.1.2.2 * Real.cos (2 * Real.pi * x.2)
    fun_prop
  have cp : ContDiff ℝ 1 (uncurry shiftedp) := by
    change ContDiff ℝ 1 fun x : (ℝ × ℝ × ℝ) × ℝ =>
      x.1.2.1 - Real.exp x.1.2.2 * Real.sin (2 * Real.pi * x.2)
    fun_prop
  have hρ : Real.exp u₀.2.2 ≠ 0 := (Real.exp_pos _).ne'
  obtain ⟨J', hJ, vE, -, -, -, mean⟩ := zero_mean (χ := shiftedχ) (p := shiftedp)
    (H := shiftedH) (c := fun _ => 2 * Real.pi * Real.exp u₀.2.2 ^ 2) (u₀ := u₀)
    isOpen_univ (mem_univ _) cχ.contDiffOn cp.contDiffOn
    (fun u _ => by simp [shiftedχ]) (by simp [shiftedp])
    (fun s _ => by
      unfold shiftedH
      exact contDiffAt_const.mul (ContDiffAt.log (by fun_prop) (ne u₀ s)))
    (fun u _ s _ => by
      have := shifted_radius u s
      simp only [shiftedH, loop]
      rw [this, Real.log_pow, Real.log_exp]
      push_cast
      ring)
    continuousOn_const
    (fun s _ => by
      rw [fd]
      have := shifted_radius u₀ s
      simp only [loop]
      rw [this]
      have d : HasDerivAt (shiftedχ u₀)
          (Real.exp u₀.2.2 * -(2 * Real.pi * Real.sin (2 * Real.pi * s))) s :=
        ((hasDerivAt_cos_lin (2 * Real.pi) s).const_mul _).const_add _
      convert d using 1
      simp [shiftedp]
      field_simp)
    (fun s _ => by
      rw [fd]
      have := shifted_radius u₀ s
      simp only [loop]
      rw [this]
      have d : HasDerivAt (shiftedp u₀)
          (-(Real.exp u₀.2.2 * (2 * Real.pi * Real.cos (2 * Real.pi * s)))) s :=
        ((hasDerivAt_sin_lin (2 * Real.pi) s).const_mul _).const_sub _
      convert d using 1
      simp [shiftedχ]
      field_simp)
  refine ⟨J', hJ, by simpa using vE, ?_, mean⟩
  rw [fd]
  have := shifted_radius u₀ 0
  simp only [loop]
  rw [this]
  simp [shiftedχ, shiftedp]
  field_simp

end PlasmaLean.Kinetic.LoopAction
