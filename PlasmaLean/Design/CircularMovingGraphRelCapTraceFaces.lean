/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceParticle
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceMag
public import PlasmaLean.Design.CircularMovingGraphCutTube
public import PlasmaLean.Design.CircularMovingGraphMovedActual

/-! # Blow-up at moving points of the corrected interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {L : ℕ → ℝ} {c d : ℕ → Space} {w : Space} {q : Plane}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}

theorem inner (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (p : Tendsto L atTop atTop) (a : Tendsto c atTop (𝓝 (movedPoint Ψ i q)))
    (b : Tendsto d atTop (𝓝 w)) (h : ∀ n, c n ∈ frontier (core v.R v.z)) :
    SideLimit L c d (core v.R v.z) (insidePlane (conormal Ψ i q) w) ∧
    SideLimit L c d (core v.S v.w) univ := by
  refine ⟨side i u.ref.oi u.reg q v.dom.oi u.inner p a b h,?_⟩
  have m := isClosed_frontier.mem_of_tendsto a (.of_forall h)
  exact ae_of_all _ fun x => ((zoom_limit p a b x).eventually
    (v.dom.oo.mem_nhds (v.nested (frontier_subset_closure m)))).mono fun _ t =>
      iff_of_true t (mem_univ _)

theorem outer (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (p : Tendsto L atTop atTop) (a : Tendsto c atTop (𝓝 (movedPoint Ψ o q)))
    (b : Tendsto d atTop (𝓝 w)) (h : ∀ n, c n ∈ frontier (core v.S v.w)) :
    SideLimit L c d (core v.R v.z) ∅ ∧
    SideLimit L c d (core v.S v.w) (insidePlane (conormal Ψ o q) w) := by
  refine ⟨?_,side o u.ref.oo u.reg q v.dom.oo u.outer p a b h⟩
  have m := isClosed_frontier.mem_of_tendsto a (.of_forall h)
  rw [v.dom.oo.frontier_eq] at m
  have n : movedPoint Ψ o q ∈ (closure (core v.R v.z))ᶜ := fun h => m.2 (v.nested h)
  exact ae_of_all _ fun x => ((zoom_limit p a b x).eventually
    (isClosed_closure.isOpen_compl.mem_nhds n)).mono fun _ t =>
      iff_of_false (fun j => t (subset_closure j)) (notMem_empty _)

theorem bulk {O J : Set Space}
    (far : ∀ R : ℝ, ∀ᶠ n in atTop, center L c d n ∉
      cthickening R (frontier (Dilation.back (L n) ⁻¹' O)))
    (which : ∀ᶠ n in atTop, ∀ x, Dilation.back (L n) (center L c d n) ∈ O ↔ x ∈ J) :
    SideLimit L c d O J := by
  refine ae_of_all _ fun x => ?_
  filter_upwards [far ‖x‖,which] with n f j
  exact (Cuts.side f (y:=center L c d n+x) (by simp)).trans (j x)


theorem planes (r : RegularMove Ψ) (i : CurvedFace) (q : Plane) (w : Space) :
    insidePlane (conormal Ψ i q) w = insidePlane (movedNormal Ψ i q) w := by
  have p := inv_pos.mpr (norm_pos_iff.mpr (r.conormal_ne i q))
  ext x
  simp only [insidePlane,mem_ofPred_eq,movedNormal,real_inner_smul_left,mul_pos_iff_of_pos_left p]

theorem normals (r : RegularMove Ψ) (i : CurvedFace) {y : ℕ → Plane}
    (h : Tendsto y atTop (𝓝 q)) :
    Tendsto (fun n => movedNormal Ψ i (y n)) atTop (𝓝 (movedNormal Ψ i q)) :=
  (r.normal_smooth i).continuous.continuousAt.tendsto.comp h

theorem tangential (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (q : Plane) :
    (∀ x ∈ K, ContinuousAt H x) ∧
    ⟪v.F (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0 ∧
    ⟪v.G (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0 ∧
    ⟪v.G (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0 ∧
    ⟪(H+v.correction.Y) (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0 := by
  obtain ⟨Ω,vac,sub,ej⟩ := u.pressure.2.2.1
  refine ⟨fun x h => vac.contDiffOn.continuousOn.continuousAt (vac.isOpen.mem_nhds (sub h)),
    ?_,?_,?_,?_⟩
  · rw [u.first,v.trace₁]
    exact u.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun u.first) q (v.tangent₁ q)
  · rw [u.first,v.trace₂]
    exact u.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun u.first) q (v.tangent₂ q)
  · rw [u.last,v.trace₃]
    exact u.reg.tangent_perp o (K := torusMap v.S v.w) (congrFun u.last) q (v.tangent₃ q)
  have ev (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
  have eq := v.trace₄ q
  rw [ev] at eq
  rw [u.last,Pi.add_apply,eq]
  exact u.reg.tangent_perp o (K := torusMap v.S v.w) (congrFun u.last) q (v.tangent₄ q)

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
