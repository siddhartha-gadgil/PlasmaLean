/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSweepPrescribed
public import PlasmaLean.Design.CircularMovingGraphAuditReferenceTori

/-! # Prescribed open radial bands require room only for the suspensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace AxisAudit

variable {P : Poly}

/-- Rechoose only the neighbourhood data. Keep the section parametrization,
its rotation angle and its suspension exactly fixed. -/
theorem shrink_seed (hh : IsHarmonic P) (s : InteriorSeed P)
    {V : Set Space} (op : IsOpen V) (h : range (torusMap s.R s.z) ⊆ V) :
    ∃ t : InteriorSeed P, t.R = s.R ∧ t.z = s.z ∧ t.ι = s.ι ∧
      t.d.Z = s.d.Z ∧ t.d.Ω = s.d.Ω ∧ t.collar ⊆ V ∧ t.collar ⊆ s.collar := by
  have vac : VacuumField domain (target P) := toroidal_vacuum 2 P hh
  obtain ⟨δ,pδ,sk,ρ,pr,ms,stable,f,r,σ,c,ε,af,pf,eq,rr,ins,sg,pc,pe,seed,ann⟩ :=
    interior_twist s.d s.tor s.launch vac (op.inter isOpen_thickening)
      (subset_inter h (self_subset_thickening s.pd _))
  exact ⟨⟨s.R,s.z,s.ι,s.γ,s.tor,s.an,s.pg,s.lg,s.ret,s.F,s.d,s.launch,δ,pδ,
    ρ,pr,ms,stable,f,r,σ,c,ε,af,pf,eq,rr,ins,sg,pc,pe,seed,ann⟩,
    rfl,rfl,rfl,rfl,rfl,sk.trans inter_subset_left,
    sk.trans (inter_subset_right.trans (thickening_subset_cthickening _ _))⟩

/-- The two prescribed rotations and the locations of the perturbed
surfaces are read off the same two embeddings. -/
def InBands (s o : InteriorSeed P) (B : Space → Space) (U : Set Space)
    (e₀ e₁ e₂ : ℝ) : Prop :=
  ∃ R z S w, Solid.Filled R z ∧ Solid.Filled S w ∧ s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    range (torusMap R z) ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁} ∧
    range (torusMap S w) ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂} ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    mirrorAxis ⊆ core R z ∧ mirrorAxis ⊆ core S w ∧
    Reading R z s.ι ∧ Reading S w o.ι ∧
    ∀ μ φ ψ : ℝ, 0 < μ →
      EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3)

theorem bands (hh : IsHarmonic P) (i o : InteriorSeed P)
    {e₀ e₁ e₂ : ℝ} (p₀ : 0 < e₀) (lt₁ : e₀ < e₁) (lt₂ : e₁ < e₂) (unit : e₂ < 1)
    (ci : range (torusMap i.R i.z) ⊆ {x | infDist x mirrorAxis ∈ Ioo e₀ e₁})
    (co : range (torusMap o.R o.z) ⊆ {x | infDist x mirrorAxis ∈ Ioo e₁ e₂})
    {K : Set Space} (cp : IsCompact K) (tube : {x | infDist x mirrorAxis ≤ e₂} ⊆ interior K)
    {l : ℝ} (pl : 0 < l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {V : Set Space} {F : Space → Space}, VacuumField V F →
      K ⊆ V → (∀ x ∈ K, ‖F x - (l • target P) x‖ < ε) →
      InBands i o F (interior K) e₀ e₁ e₂ := by
  obtain ⟨u,_,_,ui,_,_,su,tu⟩ := shrink_seed hh i
    (isOpen_Ioo.preimage (continuous_infDist_pt _)) ci
  obtain ⟨v,_,_,vo,_,_,sv,tv⟩ := shrink_seed hh o
    (isOpen_Ioo.preimage (continuous_infDist_pt _)) co
  obtain ⟨ε,p,go⟩ := prescribed hh u v p₀ lt₁ lt₂ unit su sv cp tube pl
  refine ⟨ε,p,?_⟩
  intro W F vac inc close
  obtain ⟨R,z,S,w,x,y,a,b,dis,mi,mo,cl,ri,st,sc,ai,ao,fi,fo,zero⟩ := go vac inc close
  refine ⟨R,z,S,w,x,y,?_,?_,a.inside.trans su,b.inside.trans sv,
    dis,mi,mo,cl,ri,st,sc,ai,ao,ui ▸ fi,vo ▸ fo,?_⟩
  · exact ⟨ui ▸ a.irr,ui ▸ a.field,a.emb,a.analytic,a.inside.trans tu⟩
  · exact ⟨vo ▸ b.irr,vo ▸ b.field,b.emb,b.analytic,b.inside.trans tv⟩
  simpa only [ui,vo] using zero

end AxisAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
