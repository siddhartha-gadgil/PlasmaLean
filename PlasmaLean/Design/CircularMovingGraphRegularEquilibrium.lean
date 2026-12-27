/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRegularEquilibrium
public import PlasmaLean.Design.CircularMovingMaterialEquilibrium

/-! # Regular pressure equations retaining the realized graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

open Frequency SmoothBoundary

open TraceProduct

private theorem graph_incident_limit {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] (h w : J) :
    Tendsto (incidentPath SurfacePair h w) (𝓝 0) (𝓝 (0,h)) := by
  have c : Continuous (incidentPath SurfacePair h w) := by unfold incidentPath; fun_prop
  have t := c.tendsto 0
  rw [show incidentPath SurfacePair h w 0 = (0,h) by simp [incidentPath] ] at t
  exact t

theorem regular_graph_equilibrium {r : ℕ} (high : 18 ≤ r)
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {h : V} (hp : 0 < μ) {l p q : ℝ} (pl : 0 < l)
    (a b : ((SurfacePair) × ℝ) × V → VectorModes) (d e : ((SurfacePair) × ℝ) × V → VectorModes)
    (ca : ContDiffAt ℝ 1 a (0,h)) (cb : ContDiffAt ℝ 1 b (0,h))
    (cd : ContDiffAt ℝ 1 d (0,h)) (ce : ContDiffAt ℝ 1 e (0,h))
    {H : Space → Space} (hh : (h : Jet K n) = jet K n H)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z)
    (o : CurvedFace) {T : Map3}
    {ξ β : ℝ} (mark : MarkedSeed T (o.X ∘ T) ξ β) (irr : Irrational ξ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range T)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (jump₁ : i.BaseJump l μ p q) (jump₂ : o.BaseJump l μ q 0)
    (ref₁ : (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).Reference i a b (0,h)) (ref₂ : (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).Reference o d e (0,h))
    (cover : core o.R o.z ⊆ K)
    (motion₁ : ∀ x, (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).PressurePath i a b (shapePath h x) (synthesis (r+1) x.1)
      (GraphMetric.spectral_shape i o oi oo (innerCompact i o nest cover) (outerCompact o cover) nest (by omega : 19 ≤ r+1) x).innerSide.Y
        (GraphMetric.spectral_shape i o oi oo (innerCompact i o nest cover) (outerCompact o cover) nest (by omega : 19 ≤ r+1) x).shell.Y)
    (motion₂ : ∀ x, (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).PressurePath o d e (shapePath h x) (synthesis (r+1) x.2)
      (GraphMetric.spectral_shape i o oi oo (innerCompact i o nest cover) (outerCompact o cover) nest (by omega : 19 ≤ r+1) x).shell.Y
        (GraphMetric.spectral_shape i o oi oo (innerCompact i o nest cover) (outerCompact o cover) nest (by omega : 19 ≤ r+1) x).outside.Y)
    (outPos : ∀ a u, 0 < o.R a u)
    (realize : ∀ᶠ w : ((SurfacePair) × ℝ) × V in 𝓝 (0,h),
      i.OnGraphs o l (w.2 : Jet K n) (synthesis (r+1) w.1.1.1) (synthesis (r+1) w.1.1.2)
        (fun r => (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (a w)) (fun r => (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (b w))
        (fun r => (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (d w)) (fun r => (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (e w)))
    {W : Set (((SurfacePair) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    i.ProjectedChange (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)) a b (periodPath (SurfacePair) h) (l⁻¹ • (longitudeField + gradient f)) →
    let change := fun (w : V) (A : Space → Space) =>
      i.FieldChange (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)) a b (incidentPath (SurfacePair) h w) 0 ∧
      o.FieldChange (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)) d e (incidentPath (SurfacePair) h w) (l⁻¹ • A)
    (∀ z : Frame K, ∃ g : HarmonicSide (core o.R o.z)ᶜ,
      MemLp g.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      change (dipoleJet incl z) (dipole μ z.centre z.u z.v + g.Y)) →
    (∃ φ : Space → ℝ, (∀ r, ContDiffAt ℝ 1 φ (o.toTestFace.map r)) ∧
      change (unitJet incl (link_ok (fun x hx => thin x (subset_closure (inc hx)))))
        (linkField μ 1 + gradient φ))
    → ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (amps : Fin N → ℝ) (x₁ : ScalarModes) (x₂ : ScalarModes) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ (let w := (((x₁,x₂),s),z)
            (∀ r, ‖(spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (b w)‖^2 - ‖(spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (a w)‖^2 = 2*(μ*(p-q)/l^2)) ∧
            (∀ r, ‖(spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (e w)‖^2 - ‖(spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (d w)‖^2 = 2*(μ*(q-0)/l^2))) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
          BoundedWinding μ (totalCurrent m ρ amps) ∧
          let C := ⋃ i, (m i).tube ρ
          let J := totalCurrent m ρ amps
          let w := (((x₁,x₂),s),z)
          IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
          (z : Jet K n) = jet K n (volumeField μ J) ∧
          ∃ v : TraceVacuum l (z : Jet K n)
            (fun r => (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (a w)) (fun r => (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (b w))
            (fun r => (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (d w)) (fun r => (spectralTrace (Nat.le_trans (by norm_num : 4 ≤ 18) high)).field r (e w)),
            Forms.torusMap v.R v.z = i.chart (synthesis (r+1) x₁) ∧
            Forms.torusMap v.S v.w = o.chart (synthesis (r+1) x₂) ∧
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) := by
  intro period change dip link
  have res := i.regular_equilibrium high incl cl hp pl a b d e ca cb cd ce hh
    s out cp radius thin sc vac inc o mark irr oi oo nest ran pos reg jump₁ jump₂ ref₁ ref₂
    cover motion₁ motion₂ outPos
    (by filter_upwards [realize] with w hw; intro U Y hU hY ej
        obtain ⟨v,_⟩ := hw
        exact ⟨v⟩)
    (inter_mem nw realize) period (fun z => by
      obtain ⟨g,mg,ch⟩ := dip z
      refine ⟨g,mg,ch,?_⟩
      have path := graph_incident_limit h (dipoleJet incl z)
      filter_upwards [path.eventually realize] with t ht
      exact OnGraphs.outer_normal i ht (by omega : 4 ≤ r+1) pl) link
  obtain ⟨N,m,ok,go⟩ := res
  refine ⟨N,m,ok,?_⟩
  filter_upwards [go] with ρ good
  obtain ⟨clear,dis,amps,x,y,t,z,mem,jumps,dens,bnd,rest⟩ := good
  refine ⟨clear,dis,amps,x,y,t,z,mem.1,jumps,dens,bnd,?_⟩
  obtain ⟨compact,away,supp,vacuum,eq,_⟩ := rest
  obtain ⟨v,inside,outside⟩ := mem.2
  exact ⟨compact,away,supp,vacuum,eq,v,inside,outside,
    v.balance vacuum away eq hp pl jumps.1 jumps.2⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
