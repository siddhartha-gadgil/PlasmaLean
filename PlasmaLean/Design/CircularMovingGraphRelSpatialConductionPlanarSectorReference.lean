/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorCollar

/-! # A single sector supporting both physical one-forms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary

variable {τ b ρ θ : ℝ} {w : Device τ b}

namespace BodyMask
variable (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w)

variable {x : Space}

theorem inside (h : x ∈ cthickening m.δ (closure (core w.v.S w.v.w))) :
    x ∈ domain := by
  apply (m.support (a := x) ?_).2
  apply subset_closure
  show m.m x ≠ 0
  rw [(m.one _ h).self_of_nhds]
  exact one_ne_zero

theorem raw_eq (h : x ∈ cthickening m.δ (closure (core w.v.S w.v.w))) :
    m.raw p θ =ᶠ[𝓝 x] p.raw θ := by
  filter_upwards [m.one x h] with y hy
  change m.m y • p.raw θ y = _
  rw [hy,one_smul]

theorem corrected_eq (h : x ∈ cthickening m.δ (closure (core w.v.S w.v.w))) :
    m.corrected p θ a =ᶠ[𝓝 x] p.corrected θ a.χ := by
  have k : m.potential p θ a =ᶠ[𝓝 x] p.potential θ a.χ := by
    filter_upwards [m.one x h] with y hy
    rw [potential,Pi.mul_apply,hy,one_mul]
  filter_upwards [m.raw_eq p θ h,k.eventuallyEq_nhds] with y u v
  rw [corrected,SectorProfile.corrected,Pi.sub_apply,Pi.sub_apply,u,gradient,
    v.fderiv_eq]
  rfl

theorem raw_reference : Reference w.v w.W (p.raw θ) (m.raw p θ) m.δ := by
  refine ⟨m.raw_regular p θ,m.compact.smul_right,?_,?_⟩
  · intro x h
    have k : x ∉ tsupport m.m := fun z => h (m.support z).1
    change m.m x • p.raw θ x = 0
    rw [image_eq_zero_of_notMem_tsupport k,zero_smul]
  intro x hx
  have e := m.raw_eq p θ hx
  exact ⟨e.self_of_nhds,by rw [fieldCurl,e.fderiv_eq]; exact (p.raw_closed θ (m.inside hx)).2⟩

theorem corrected_reference :
    Reference w.v w.W (p.corrected θ a.χ) (m.corrected p θ a) m.δ := by
  refine ⟨m.corrected_regular p θ a,m.corrected_compact p θ a,
    fun _ h => m.corrected_off p θ a (fun z => h (m.support z).1),?_⟩
  intro x hx
  have e := m.corrected_eq p θ a hx
  refine ⟨e.self_of_nhds,?_⟩
  rw [fieldCurl,e.fderiv_eq]
  exact (p.corrected_closed θ a.smooth (m.inside hx)).2

theorem sector_ready :
    ∀ᶠ Λ in atTop, Probe w.v Λ (Conduction.scale Λ (m.raw p θ)) ∧
      Probe w.v Λ (Conduction.scale Λ (m.corrected p θ a)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),carrier_eventually w.v m.width] with Λ pl h
  exact ⟨((m.raw_reference p θ).ready pl h).1,((m.corrected_reference p θ a).ready pl h).1⟩

/-- Outside the designated angular sector the actual compact detector
fields vanish, as does the potential converting one to the other. -/
theorem outside (h : 0 < ρ) (x : Space) (k : alignment θ x ≤ 1-ρ) :
    m.raw p θ x = 0 ∧ m.potential p θ a x = 0 ∧ m.corrected p θ a x = 0 := by
  have z := p.off (alignment θ x) (by linarith)
  have r : m.raw p θ x = 0 := by
    change m.m x • p.raw θ x = 0
    rw [SectorProfile.raw,SectorProfile.weight,z,zero_smul,smul_zero]
  refine ⟨r,?_,?_⟩
  · rw [potential,Pi.mul_apply,SectorProfile.potential,SectorProfile.weight,z,zero_mul,mul_zero]
  by_cases b : x ∈ tsupport m.m
  · have u : m.potential p θ a =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(alignment_smooth θ (m.support b).2).continuousAt.eventually
        (gt_mem_nhds (show alignment θ x < 1-ρ/2 by linarith))] with y hy
      rw [potential,Pi.mul_apply,SectorProfile.potential,SectorProfile.weight,p.off _ (le_of_lt hy),
        zero_mul,mul_zero]
    rw [corrected,Pi.sub_apply,r,gradient,u.fderiv_eq,fderiv_const_apply,map_zero,sub_zero]
  exact m.corrected_off p θ a b

theorem traces :
    ∃ α γ, (∀ q : Plane, m.corrected p θ a (movedPoint w.Ψ w.i q) =
      p.angular α q.2 • a.A (movedPoint w.Ψ w.i q)) ∧
      (∀ q : Plane, m.corrected p θ a (movedPoint w.Ψ w.o q) =
        p.angular γ q.2 • a.A (movedPoint w.Ψ w.o q)) := by
  obtain ⟨α,i⟩ := p.angular_trace (device_inner w) θ
  obtain ⟨γ,o⟩ := p.angular_trace (device_outer w) θ
  have e (z : Space) (h : z ∈ closure (core w.v.S w.v.w)) (l : a.χ z = 0) :
      m.corrected p θ a z = p.weight θ z • a.A z := by
    rw [(m.corrected_reference p θ a |>.agrees z (self_subset_cthickening _ h)).1,
      p.corrected_at θ a.smooth (body_axial w.v h : z ∈ domain) l,
      (a.reference.agrees z (self_subset_cthickening _ h)).1]
  exact ⟨α,γ,fun q => by rw [e _ (inner_body w q) (a.zero_inner q),i],
    fun q => by rw [e _ (outer_body w q) (a.zero_outer q),o]⟩

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
