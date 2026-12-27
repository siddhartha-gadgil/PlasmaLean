/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorTwist
public import PlasmaLean.Design.CircularMovingInterior

/-! # Separated twist sections in the plasma interior -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

/-- An interior twist section, retaining both the Diophantine reference data and
a common area preserving annulus for all nearby vacuum return maps. -/
structure InteriorSeed (p : Poly) where
  R : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  ι : ℝ
  γ : ℝ
  tor : IrrationalTorus p R z ι
  an : AnalyticOnNhd ℝ (torusMap R z) univ
  pg : 0 < γ
  lg : γ ≤ 1
  ret : ι ∈ CoilControl.retained (2*γ) 1
  F : Flow p (2*π)
  d : SectionWitness F R z ι
  launch : ∀ t, d.Z t ∈ F.LaunchDomain
  δ : ℝ
  pd : 0 < δ
  ρ : ℝ
  pr : 0 < ρ
  sub : cthickening ρ (range d.Z) ⊆ F.LaunchDomain
  stable : Stable (target p) (2*π) (thickening δ (range (torusMap R z))) (cthickening ρ (range d.Z))
  f : ℝ → ℝ
  r : ℝ
  σ : ℝ
  c : ℝ
  ε : ℝ
  af : AnalyticOnNhd ℝ f univ
  pf : Function.Periodic f (2*π)
  eq : range (fun x => d.chart.C (x,f x)) = range d.Z
  rad : 0 < r
  ins : band f r ⊆ strip d
  sg : |σ| = 1
  pc : 0 < c
  pe : 0 < ε
  seed : ∀ q ∈ band f r, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2
  ann : Annular d (band f r) σ c (thickening δ (range (torusMap R z))) ε

variable {p : Poly}

def InteriorSeed.collar (s : InteriorSeed p) :=
  cthickening s.δ (range (torusMap s.R s.z))

theorem InteriorSeed.compact (s : InteriorSeed p) : IsCompact s.collar :=
  s.tor.2.2.2.2.1.periodicTorus.isCompact_range_torusMap.cthickening

theorem InteriorSeed.contains (s : InteriorSeed p) : range (torusMap s.R s.z) ⊆ s.collar :=
  self_subset_cthickening _

theorem interior_seed (sm : SmallInterior p) (hh : IsHarmonic p) {a : ℝ} (ha : 0 < a) :
    ∃ (s : InteriorSeed p) (b : ℝ), 0 < b ∧
      {x | infDist x mirrorAxis < b} ⊆ core s.R s.z ∧
      closure (core s.R s.z) ⊆ {x | infDist x mirrorAxis < a} ∧
      s.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo b a} := by
  let t := min (a/2) (1/2)
  have pt : 0 < t := lt_min (half_pos ha) (by norm_num)
  have ta : t < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have lt : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨R,z,ι,γ,o,an,pg,lg,ret,⟨F,d,la⟩,rad⟩ := sm t pt
  obtain ⟨m,pm,lo⟩ := attained_radius o rad
  have cc := confining_core hh o pm lo (fun q => (rad q).2) lt one_pos
  have cl : closure (core R z) ⊆ {x | infDist x mirrorAxis ≤ t} :=
    closure_minimal (fun _ hx => (show infDist _ mirrorAxis < t from cc.outer hx).le)
      (isClosed_le (continuous_infDist_pt _) continuous_const)
  have sub : range (torusMap R z) ⊆ {x | infDist x mirrorAxis ∈ Ioo (m/2) a} := by
    rintro _ ⟨q,rfl⟩
    exact ⟨(half_lt_self pm).trans_le (lo.2 (mem_range_self q)),(rad q).2.trans ta⟩
  have vac : VacuumField domain (target p) := toroidal_vacuum 2 p hh
  obtain ⟨δ,pδ,sk,ρ,pr,ms,stable,f,r,σ,c,ε,af,pf,eq,rr,ins,sg,pc,pe,seed,ann⟩ :=
    interior_twist d o la vac (isOpen_Ioo.preimage (continuous_infDist_pt _)) sub
  exact ⟨⟨R,z,ι,γ,o,an,pg,lg,ret,F,d,la,δ,pδ,ρ,pr,ms,stable,f,r,σ,c,ε,af,pf,eq,
    rr,ins,sg,pc,pe,seed,ann⟩,m/2,half_pos pm,
    fun _ hx => cc.inner (lt_trans hx (half_lt_self pm)),fun _ hx => lt_of_le_of_lt (cl hx) ta,sk⟩

/-- The collars are disjoint, and all trajectories in either annular return
problem stay in the prescribed interior set. -/
theorem interior_seed_pair (sm : SmallInterior p) (hh : IsHarmonic p) {a : ℝ} (ha : 0 < a)
    {V : Set Space} (sub : {x | infDist x mirrorAxis < a} ⊆ V) :
    ∃ i o : InteriorSeed p, i.collar ⊆ V ∧ o.collar ⊆ V ∧ Disjoint i.collar o.collar ∧
      i.collar ⊆ core o.R o.z ∧ closure (core i.R i.z) ⊆ core o.R o.z ∧
      core i.R i.z ⊂ core o.R o.z ∧ closure (core o.R o.z) ⊆ V := by
  obtain ⟨o,b,pb,ib,oa,co⟩ := interior_seed sm hh ha
  obtain ⟨i,_,_,_,ic,ci⟩ := interior_seed sm hh pb
  have inO : i.collar ⊆ core o.R o.z := fun _ hx => ib (ci hx).2
  have s := ic.trans ib
  refine ⟨i,o,inO.trans (subset_closure.trans (oa.trans sub)),fun _ hx => sub (co hx).2,
    disjoint_left.mpr (fun _ hi ho => (ci hi).2.not_ge (co ho).1.le),
    inO,s,⟨subset_closure.trans s,?_⟩,oa.trans sub⟩
  intro h
  have m : torusMap i.R i.z 0 ∈ range (torusMap i.R i.z) := mem_range_self 0
  exact pathComponentIn_subset (h (inO (i.contains m))) m

end Persist
end PlasmaLean.Circular.Construction.Flow
