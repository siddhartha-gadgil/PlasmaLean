/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpLocal

/-! # Weak work in a material collar at a single time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Jump

variable {r μ p ρ γ t : ℝ} {P : ℝ → Space ≃ₜ Space} {D Ω : Set Space}
    {V X B : Space → Space} {c x : Space}


theorem piola (pr : 0 < r) (o : IsOpen Ω) (xs : x ∈ interior D)
    (eq : EqOn (P t) (fun y => r • y + c) (Ω ∩ D)) (v : tsupport V ⊆ Ω)
    (z : EqOn (X ∘ P t) V D) (B : Space → Space) (μ p ρ γ : ℝ) :
    piolaWork B P μ p ρ γ t (X ∘ P t) x =
      (r⁻¹ ^ 2 * first V B (μ*p) x - (μ*p * defect r γ) * fieldDiv V x) +
        μ * ρ * ⟪V x,acceleration P t x⟫ := by
  have g : X ∘ P t =ᶠ[𝓝 x] V := by
    filter_upwards [mem_interior_iff_mem_nhds.mp xs] with y hy
    exact z hy
  rw [piolaWork,g.fderiv_eq,g.self_of_nhds]
  by_cases i : x ∈ Ω
  · have e : ⇑(P t) =ᶠ[𝓝 x] fun y => r • y + c := by
      filter_upwards [o.mem_nhds i,mem_interior_iff_mem_nhds.mp xs] with y a b
      exact eq ⟨a,b⟩
    rw [pressure pr e]
  have e : V =ᶠ[𝓝 x] (0 : Space → Space) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => i (v h))
  simp [Material.contract,first,fieldDiv,e.fderiv_eq,divOp]

theorem work (pr : 0 < r) (o : IsOpen Ω)
    (eq : EqOn (P t) (fun y => r • y + c) (Ω ∩ D)) (v : tsupport V ⊆ Ω)
    (z : EqOn (X ∘ P t) V D) (s : Side D B) (u : Regular P) (j : Oriented P t D)
    (i : ∀ᵐ x ∂volume.restrict D, x ∈ interior D) (d : ContDiff ℝ 1 V)
    (f : ContDiff ℝ 1 X) (μ p ρ γ : ℝ) :
    (∫ x in P t '' D, spatialWork B P μ p ρ γ t X x) =
      (r⁻¹ ^ 2 * (∫ x in D, first V B (μ*p) x) - (μ*p * defect r γ) *
        ∫ x in D, fieldDiv V x) + μ * ρ * ∫ x in D, ⟪V x,acceleration P t x⟫ := by
  have h : ContDiff ℝ 1 (P t) := (show ContDiff ℝ 2 (P t) from
    u.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have a : IntegrableOn (first V B (μ*p)) D :=
    first_integrable s.cp s.md (side_mem s) (continuousOn_const (c:=μ*p))
      (fun _ _ => d.contDiffAt)
  have b := Rest.div_int s.cp d
  have g : Continuous (acceleration P t) :=
    (continuous_acceleration u).comp (continuous_const.prodMk continuous_id)
  have l : IntegrableOn (fun x => ⟪V x,acceleration P t x⟫) D :=
    ((d.continuous.inner g).continuousOn.integrableOn_compact s.cp).mono_set subset_closure
  have he := piola_spatial s.md u j B μ p ρ γ
    (fun x _ => (f.comp h).differentiable one_ne_zero x)
  rw [Function.comp_assoc,(P t).self_comp_symm,Function.comp_id] at he
  rw [← he,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_sub (a.const_mul _) (b.const_mul _),
    ← integral_add ((a.const_mul _).sub' (b.const_mul _)) (l.const_mul _)]
  apply integral_congr_ae
  filter_upwards [i] with x hx
  exact piola pr o hx eq v z B μ p ρ γ

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
