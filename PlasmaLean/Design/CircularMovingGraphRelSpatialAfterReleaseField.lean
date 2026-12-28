/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalWall
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyWave

/-! # Localization of the nonlinear electromagnetic disturbance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- A single collar around both launch discontinuities. The launch radii
are measured in the same spatial units as the width. -/
def collar (v : TraceVacuum l j A₀ B₀ D₀ E₀) (d h : ℝ) :=
  cthickening h (frontier (Dilation.back d ⁻¹' core v.R v.z) ∪
    frontier (Dilation.back d ⁻¹' core v.S v.w))

theorem collar_compact (v : TraceVacuum l j A₀ B₀ D₀ E₀) (pl : 0 < Λ) (h : ℝ) :
    IsCompact (collar v Λ h) :=
  ((IsCompact.of_isClosed_subset (Dilation.scale_compact pl v.dom.ci) isClosed_frontier
    frontier_subset_closure).union
    (IsCompact.of_isClosed_subset (Dilation.scale_compact pl v.dom.co) isClosed_frontier
      frontier_subset_closure)).cthickening

theorem collar_iff {d h : ℝ} {z : Space} :
    z ∉ collar v d h ↔ z ∉ cthickening h (frontier (Dilation.back d ⁻¹' core v.R v.z)) ∧
      z ∉ cthickening h (frontier (Dilation.back d ⁻¹' core v.S v.w)) := by
  rw [collar,cthickening_union,mem_union,not_or]

theorem local_current {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ collar v Λ 13 →
      Discrepancy.Exterior.cellFlow masses (charges (chargeUnit ε)) (r.cells t z) = 0 := by
  filter_upwards [r.clear.clear t ht] with z f h
  obtain ⟨h₁,h₂⟩ := collar_iff.mp h
  specialize f h₁ h₂
  by_cases i : Dilation.back Λ z ∈ core v.R v.z
  · rw [f.first i]
    exact Discrepancy.Exterior.radial_zero masses_pos _ (inventory x).radial
      ((inventory x).cell_ae t)
  by_cases o : Dilation.back Λ z ∈ core v.S v.w
  · rw [f.second o i]
    exact Discrepancy.Exterior.radial_zero masses_pos _ (inventory y).radial
      ((inventory y).cell_ae t)
  rw [f.outside o,Discrepancy.Exterior.cellFlow]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with p hp
  rw [hp,Pi.zero_apply,zero_smul]
  rfl

/-- The actual nonlinear source vanishes in the two undisturbed radial
zones and in the undisturbed vacuum. -/
theorem current_support :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ z ∂volume,
      z ∉ collar v Λ 13 → (-r.run.J t) z = 0 := by
  filter_upwards [r.traces.slices,r.run.whole.current,ae_restrict_mem measurableSet_Ioc]
    with t a b ht
  filter_upwards [a,b,r.local_current (Ioc_subset_Icc_self ht),Lp.coeFn_neg (r.run.J t)]
    with z hx hy hz hn h
  rw [hn,Pi.neg_apply,hy,neg_eq_zero]
  rw [hx] at hz
  exact hz h

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : 0 < Λ)

include wall pl in
/-- Propagation from the entire current collar costs at most the elapsed
time in units with light speed one. No linearization is used. -/
theorem frozen_off_collar {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ collar v Λ (t+13) →
      forced (r.run.run 0).u₀ (fun s => -r.run.J s) t z = (r.run.run 0).u₀ z := by
  have st (a : Space) (h : ℝ) (hs : Disjoint (closedBall a h) (collar v Λ 13)) :
      WaveZone.Stationary (r.run.run 0).u₀ a h := by
    apply (r.run.run 0).nominal.2.2.2
    intro z hz
    have k : z ∉ collar v Λ 13 := disjoint_left.mp hs hz
    obtain ⟨f,g⟩ := collar_iff.mp k
    exact CompleteRun.shield wall pl f g (mem_closedBall_self (by norm_num))
  have src : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ z ∂volume,
      z ∉ cthickening s (collar v Λ 13) → (-r.run.J s) z = 0 :=
    r.current_support.mono fun s hs => hs.mono fun z hz h =>
      hz fun a => h (self_subset_cthickening _ a)
  have e := WaveZone.exterior_frozen (collar_compact v pl 13) st src
    r.run.whole.timeInt.neg ht
  exact e.mono fun z hz h => hz fun m => h
    (cthickening_cthickening_subset ht.1 (by norm_num : (0:ℝ) ≤ 13) _ m)

theorem collar_scale (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ h : ℝ) :
    collar v (SI.light*Λ) (SI.light*h) = Dilation.back SI.light ⁻¹' collar v Λ h := by
  rw [collar,collar,← CompleteRun.scale_preimage,← CompleteRun.scale_preimage,
    frontier_scale light_pos,frontier_scale light_pos,← preimage_union,Operation.closed_scale light_pos]

include wall pl in
/-- Exact SI electromagnetic agreement throughout the vessel off the expanding
collar, for every time including the two endpoints. -/
theorem fields_off_collar {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, Dilation.back (SI.light*Λ) z ∈ W →
      z ∉ collar v (SI.light*Λ) (SI.light*(t+13)) →
      r.system.E t z = 0 ∧
      r.system.B t z = magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) z) := by
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  rw [collar_scale]
  filter_upwards [r.certified.fields t ht,m.ae (r.frozen_off_collar wall pl ht),
    m.ae (r.run.run 0).nominal.2.2.1] with z f e b hw h
  specialize f hw
  dsimp only at f
  rw [e h,b,Function.comp_apply,CompleteRun.scale_back,RelBackground.read_magnetic,
    RelBackground.read_electric,Pi.sub_apply,sub_add_cancel,smul_zero] at f
  exact f

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
