/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodStack
public import PlasmaLean.Design.CircularMovingGraphReferenceUnscale

/-! # Calibrated periods in a realized reference stack -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

private theorem trace_vacuum_of_open {i : CurvedFace} {B : Space → Space} {D : Set Space}
    (v : VacuumField D B) (sub : range i.toTestFace.map ⊆ D) : FaceVacuum i B :=
  ⟨fun q => (v.analyticOnNhd _ (sub (mem_range_self q))).differentiableAt,
   fun q => v.div_eq_zero _ (sub (mem_range_self q)),
   fun q => v.curl_eq_zero _ (sub (mem_range_self q))⟩

theorem ReferenceStack.exact {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}
    (r : ReferenceStack i o l μ p q U V D) (hp : 0 < μ) (pl : 0 < l)
    {K : Set Space} [CompactSpace ↥K] {n : ℕ}
    (inside : closure (core o.R o.z) ⊆ interior K)
    {H I : Space → Space}
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) {O : Set Space}
    (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ O) (vac : VacuumField O I)
    (inc : K ⊆ core s.R s.z)
    {W : Set ((SurfacePair × ℝ) × Jet K n)} (nw : W ∈ 𝓝 (0,l • jet K n I))
    {E : Set TraceTuple} (near : NearTraces i o E) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (amps : Fin N → ℝ) (x₁ : ScalarModes) (x₂ : ScalarModes) (s : ℝ) (z : loopSpan K n μ),
          (((x₁,x₂),s),z.val) ∈ W ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
          (0 < N ∧ amps ≠ 0 ∧ totalCurrent m ρ amps ≠ 0) ∧
          (0 < volume (Function.support (totalCurrent m ρ amps))) ∧
          BoundedWinding μ (totalCurrent m ρ amps) ∧
          let C := ⋃ i, (m i).tube ρ
          let J := totalCurrent m ρ amps
          IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
          (z : Jet K n) = jet K n (volumeField μ J) ∧
          ∃ A B D F : VectorModes, ((x₁,x₂),A,B,D,F) ∈ E ∧
            (∀ r, ‖evaluated B r‖^2 - ‖evaluated A r‖^2 = 2*(μ*(p-q)/l^2)) ∧
            (∀ r, ‖evaluated F r‖^2 - ‖evaluated D r‖^2 = 2*(μ*(q-0)/l^2)) ∧
            ∃ v : TraceVacuum l (z : Jet K n) (evaluated A) (evaluated B) (evaluated D) (evaluated F),
            Forms.torusMap v.R v.z = i.chart (synthesis 19 x₁) ∧
            Forms.torusMap v.S v.w = o.chart (synthesis 19 x₂) ∧
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) ∧
            PeriodAudit.Ratios i o i.X i.Y (volumeField μ J) s v := by
  obtain ⟨T,ξ,β,⟨mark⟩,irr,ran⟩ := r.mark
  have outside : range o.toTestFace.map ⊆ K := by
    apply Subset.trans _ (inside.trans interior_subset)
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  have dom : Stress.StackDomains i.R i.z o.R o.z U V K :=
    { r.dom with outside := fun _ m => ⟨(r.dom.outside m).1,outside m⟩ }
  have vg (x) (hx : x ∈ core o.R o.z \ core i.R i.z) : x ∈ V :=
    r.dom.middle ⟨subset_closure hx.1,hx.2⟩
  have vi (x) (hx : x ∈ core i.R i.z) : x ∈ U := r.dom.first (subset_closure hx)
  exact PeriodAudit.stack_coil_equilibrium i o r.pi r.po dom r.oi r.oo r.nest inside
    (F := i.X) (G := i.Y)
    ⟨U,r.vi.isOpen,inter_subset_left.trans r.dom.first,
      fun x hx => (r.vi.analyticOnNhd x hx).contDiffAt.contDiffWithinAt⟩
    ⟨V,r.vg.isOpen,inter_subset_left.trans r.dom.middle,
      fun x hx => (r.vg.analyticOnNhd x hx).contDiffAt.contDiffWithinAt⟩
    ch a ma base
    (fun x hx => ⟨r.vi.curl_eq_zero _ (vi x hx.1),r.vi.div_eq_zero _ (vi x hx.1)⟩)
    (fun x hx => ⟨r.vg.curl_eq_zero _ (vg x hx.1),r.vg.div_eq_zero _ (vg x hx.1)⟩)
    vh (fun _ => rfl) (fun _ => rfl) (fun _ => by rw [r.same]) ho l hp pl r.ji r.jo
    (trace_vacuum_of_open r.vi (fun _ h => (dom.inside h).1))
    (trace_vacuum_of_open r.vg (fun _ h => (dom.inside h).2))
    (trace_vacuum_of_open (r.same.symm ▸ r.vg) (fun _ h => (dom.outside h).1))
    (trace_vacuum_of_open (r.unscaled_vac pl) (fun _ h => (r.dom.outside h).2))
    r.vg (fun q => (dom.inside (mem_range_self q)).2) s out cp radius thin sc vac inc
    mark irr ran nw near

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
