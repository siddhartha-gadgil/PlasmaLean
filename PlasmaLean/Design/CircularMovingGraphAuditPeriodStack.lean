/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodExact

/-! # Finite-thickness coils with prescribed current multiplier and cubic correction decay -/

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

namespace PeriodAudit

theorem stack_coil_equilibrium (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) (interior K) F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
    {I : Space → Space}
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    [CompactSpace ↥K] {n : ℕ} (l : ℝ)
    {μ p q : ℝ} (hp : 0 < μ) (pl : 0 < l) (ji : i.BaseJump l μ p q) (jo : o.BaseJump l μ q 0)
    (ix : FaceVacuum i i.X) (iy : FaceVacuum i i.Y)
    (ox : FaceVacuum o o.X) (oy : FaceVacuum o o.Y)
    {Ω : Set Space} (shell : VacuumField Ω i.Y) (mem : ∀ q, i.toTestFace.map q ∈ Ω)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) {O : Set Space}
    (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ O) (vac : VacuumField O I)
    (inc : K ⊆ core s.R s.z)
    {T : Map3} {ξ β : ℝ} (mark : MarkedSeed T (o.X ∘ T) ξ β) (irr : Irrational ξ)
    (ran : range o.toTestFace.map = range T)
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
          ∃ A B D Z : VectorModes, ((x₁,x₂),A,B,D,Z) ∈ E ∧
            (∀ r, ‖evaluated B r‖^2 - ‖evaluated A r‖^2 = 2*(μ*(p-q)/l^2)) ∧
            (∀ r, ‖evaluated Z r‖^2 - ‖evaluated D r‖^2 = 2*(μ*(q-0)/l^2)) ∧
            ∃ v : TraceVacuum l (z : Jet K n) (evaluated A) (evaluated B) (evaluated D) (evaluated Z),
            Forms.torusMap v.R v.z = i.chart (synthesis 19 x₁) ∧
            Forms.torusMap v.S v.w = o.chart (synthesis 19 x₂) ∧
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) ∧
            Ratios i o F G (volumeField μ J) s v := by
  let h : loopSpan K n μ := ⟨l • jet K n I,(loopSpan K n μ).smul_mem l
    (s.vacuum_jet_mem n out cp radius thin sc vac inc hp)⟩
  have sub : K ⊆ O := inc.trans (subset_closure.trans sc)
  have vk := vac.mono isOpen_interior (interior_subset.trans sub)
  obtain ⟨f,g,cf',mg,_,A,B,C,D,ca,cb,cc,cd,ri,ro,paths,per,pairs,graphs⟩ :=
    loop_pressure_paths i o pi po dom oi oo nest inside cf cg ch vk.contDiffOn
      (fun x hx => ⟨vk.curl_eq_zero x hx,vk.div_eq_zero x hx⟩) a ma base vf vg vh
      fi gi go ho l (jet K n I) (jetValue_vacuum vac sub n) pl ji jo ix iy ox oy
      h rfl shell mem
  have inc' : range o.toTestFace.map ⊆ K := by
    apply Subset.trans _ (inside.trans interior_subset)
    rw [o.closure_core_eq oo]
    exact subset_union_right
  obtain ⟨dip,unit⟩ := loop_directions i o h pl A B C D inc'
    (link_ok (fun x hx => thin x (subset_closure (inc hx)))) g mg pairs
  have hh : h.val = jet K n (fun x => l • I x) :=
    (jet_smul n (fun x hx => (vac.analyticOnNhd x (sub hx)).contDiffAt) l).symm
  let P := fun w : (SurfacePair × ℝ) × loopSpan K n μ =>
    ((w.1.1,relative i l w.1.2),w.2.val)
  have nh : P ⁻¹' W ∈ 𝓝 (0,h) :=
    (show Continuous P by unfold P relative; fun_prop).continuousAt
      (show W ∈ 𝓝 (P (0,h)) from by simpa [P,relative,h] using! nw)
  have thinO (x) (m : x ∈ closure (core o.R o.z)) :=
    thin x (subset_closure (inc (interior_subset (inside m))))
  have toX : Tendsto (fun w : (SurfacePair × ℝ) × loopSpan K n μ => w.1.1.2)
      (𝓝 (0,h)) (𝓝 (0:ScalarModes)) := continuousAt_fst.fst.snd
  have cancel := toX.eventually (exterior_cancellation o oo po dom.co thinO inside)
  have exacts := graphs.mono (fun _ t => t.2)
  have inGraph := graphs.mono (fun _ t => t.1)
  have nz : ∀ᶠ w : (SurfacePair × ℝ) × loopSpan K n μ in 𝓝 (0,h), w.2.val ≠ 0 :=
    (show ContinuousAt (fun w : (SurfacePair × ℝ) × loopSpan K n μ => w.2.val) (0,h) from
      (continuous_subtypeVal.comp continuous_snd).continuousAt).eventually
      (eventually_ne_nhds (reference_jet_ne o n pl inside oo vac sub a base ho))
  have keep := near.pull ca cb cc cd ri ro
  obtain ⟨N,m,ok,go'⟩ := i.regular_graph_equilibrium (r := 18) le_rfl le_rfl
    isClosed_closure hp pl A B C D ca cb cc cd hh s out cp radius thin sc (vac.smul l) inc
    o mark irr oi oo nest ran pi (fun x => (cf'.of_le (by norm_num)).contDiffAt)
    ji jo ri ro (subset_closure.trans (inside.trans interior_subset))
    (fun x => (paths x).1) (fun x => (paths x).2) po inGraph
      (inter_mem nh (inter_mem nz (inter_mem keep (inter_mem exacts cancel)))) per dip unit
  refine ⟨N,m,ok,?_⟩
  filter_upwards [go'] with ρ good
  obtain ⟨clear,dis,b,x,y,t,z,⟨w,nz',pres,pr,ex⟩,jumps,dens,bnd,cp',away,supp,vac',eq,v,inn,outer,bal⟩ := good
  have ne : jet K n (volumeField μ (totalCurrent m ρ b)) ≠ 0 := by rw [← eq]; exact nz'
  refine ⟨clear,dis,b,x,y,relative i l t,z,w,dens,winding_nonzero ne,winding_positive_volume ne,bnd,
    cp',away,supp,vac',eq,_,_,_,_,pres,jumps.1,jumps.2,v,inn,outer,bal,?_⟩
  exact ⟨fun φ => (match_period inn v.trace₁ φ).trans (pr.1 φ),
    fun φ => (match_period inn v.trace₂ φ).trans (pr.2.1 φ),
    fun φ => (match_period outer v.trace₃ φ).trans (pr.2.2 φ),
    ex v.dom.outer outer (vac'.mono isOpen_interior (interior_subset.trans away)) v.correction,
    FarAudit.corrected v vac' away eq s out cp inc⟩

end PeriodAudit
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
