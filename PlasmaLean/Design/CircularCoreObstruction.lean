/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureObstruction

/-! # A core obstruction for the fixed-mean pressure construction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

/-- Weak incompressibility with zero normal flux. Tests can have nonzero
boundary values. Only the gradient on the compact region is used. -/
def WeakNoFlux (D : Set Space) (B : Space → Space) : Prop :=
  ∀ (u : Space → ℝ) (g : Space → Space), ContinuousOn g D →
    (∀ x ∈ D, HasFDerivAt u (innerSL ℝ (g x)) x) → (∫ x in D, ⟪B x,g x⟫) = 0

/-- In a fixed period class, two no-flux fields differing by a gradient agree.
The exactness of the difference is an explicit hypothesis. -/
theorem no_flux_rigidity {D : Set Space} (compact : IsCompact D)
    (reg : D ⊆ closure (interior D)) {B C : Space → Space} (cB : ContinuousOn B D)
    (cC : ContinuousOn C D) (hb : WeakNoFlux D B) (hc : WeakNoFlux D C)
    {a : ℝ} {u : Space → ℝ}
    (du : ∀ x ∈ D, HasFDerivAt u (innerSL ℝ (C x - a • B x)) x) :
    ∀ x ∈ D, C x = a • B x := by
  let g := fun x => C x - a • B x
  have cg : ContinuousOn g D := cC.sub ((continuousOn_const (c := a)).smul cB)
  have e : (∫ x in D, ⟪g x,g x⟫) = 0 := by
    have id (x : Space) : ⟪g x,g x⟫ = ⟪C x,g x⟫ - a*⟪B x,g x⟫ := by
      change ⟪C x - a • B x,g x⟫ = _
      rw [inner_sub_left,real_inner_smul_left]
    simp_rw [id]
    have ib : IntegrableOn (fun x => a*⟪B x,g x⟫) D :=
      ((continuousOn_const (c := a)).mul (cB.inner (𝕜 := ℝ) cg)).integrableOn_compact compact
    rw [integral_sub ((cC.inner (𝕜 := ℝ) cg).integrableOn_compact compact) ib,
      integral_const_mul,hb u g cg du,hc u g cg du,mul_zero,sub_zero]
  have ae := (integral_eq_zero_iff_of_nonneg (f := fun x => ⟪g x,g x⟫)
    (fun x => real_inner_self_nonneg) ((cg.inner (𝕜 := ℝ) cg).integrableOn_compact compact)).mp e
  have onD := Measure.eqOn_of_ae_eq ae (cg.inner (𝕜 := ℝ) cg) continuousOn_const reg
  intro x hx
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (onD hx))

/-- Exact balance with nonzero jump cannot keep the specified mean if the
inner field and the seed satisfy the stated core and period hypotheses. -/
theorem NoRescaling.core_obstruction {R z : ℝ → ℝ → ℝ} (h : NoRescaling p R z)
    {D : Set Space} (compact : IsCompact D) (reg : D ⊆ closure (interior D))
    (surf : range (torusMap R z) ⊆ D)
    {C : Space → Space} (cb : ContinuousOn (target p) D) (cc : ContinuousOn C D)
    (hb : WeakNoFlux D (target p)) (hc : WeakNoFlux D C)
    {a : ℝ} {u : Space → ℝ}
    (du : ∀ x ∈ D, HasFDerivAt u (innerSL ℝ (C x - a • target p x)) x)
    {O : ℝ × ℝ → Space} {μ pi po L : ℝ} (hp : 0 < μ)
    (mean : ∀ q, C (torusMap R z q) + O q = (2*L) • target p (torusMap R z q))
    (jump : ∀ q, pi + ‖C (torusMap R z q)‖^2 / (2*μ) = po + ‖O q‖^2 / (2*μ)) :
    pi = po := by
  apply h μ pi po a (2*L-a) hp
  intro q
  have eq := no_flux_rigidity compact reg cb cc hb hc du _ (surf (mem_range_self q))
  rw [sub_smul,← eq,← mean,add_sub_cancel_left]
  exact jump q

end PlasmaLean.Circular.Construction.Flow
