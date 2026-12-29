/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCollarLaunch

/-! # Subtracting runs at unrelated angular diffusion strengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

namespace CollarEnergy

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

variable {L' C' : ℝ} {s' : Sensors} {β : Fin 6 → ℝ}
    (q : MeteredRun d.v d.H x y ε P P₀ R N Q L' s' (fun i z => β i/z^3) d.W C' Λ)

variable {U : Set Space} {t : ℝ}

/-- Neither the angular coefficients nor the momentum support need to agree. -/
theorem cells_agree (sub : collar d.v Λ 23 ⊆ U) (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ U → r.cells t z = q.cells t z := by
  filter_upwards [r.clear.clear t ht,q.clear.clear t ht] with z f g h
  have k : z ∉ collar d.v Λ 13 :=
    fun m => h (sub (cthickening_mono (by norm_num : (13:ℝ) ≤ 23) _ m))
  obtain ⟨a,b⟩ := collar_iff.mp k
  specialize f a b
  specialize g a b
  by_cases e : Dilation.back Λ z ∈ core d.v.R d.v.z
  · rw [f.first e,g.first e]
  by_cases o : Dilation.back Λ z ∈ core d.v.S d.v.w
  · rw [f.second o e,g.second o e]
  rw [f.outside o,g.outside o]

theorem wave_agree (pl : 0 < Λ) (sub : collar d.v Λ 23 ⊆ U) (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ U → wave r t z = wave q t z := by
  filter_upwards [r.frozen_off_collar d.wall pl ht,q.frozen_off_collar d.wall pl ht,
    (r.run.run 0).nominal.2.2.1,(q.run.run 0).nominal.2.2.1] with z f g i j h
  have k : z ∉ collar d.v Λ (t+13) :=
    fun m => h (sub (cthickening_mono (by linarith [ht.2] : t+13 ≤ 23) _ m))
  exact (f k).trans (i.trans (j.symm.trans (g k).symm))

theorem loss_bounds (pm : 0 ≤ P.A+10*N) (t : ℝ) (z : Space) :
    losses r t z ∈ Icc (0:ℝ) (Sensors.limit P) :=
  (Operation.removed_meter (L:=L) (P:=P) d.a.p pm).bound _
    ((Operation.cells_of_traces pm r.traces).packed t z)

/-- The two energy balances have the same extensive part. Only the losses
on the exceptional set can increase the difference during the ten seconds. -/
theorem compare_runs (a : ∀ i, 0 ≤ α i) (b : ∀ i, 0 ≤ β i)
    (pm : 0 ≤ P.A+10*N) (pl : 0 < Λ) (hu : MeasurableSet U)
    (fin : volume U ≠ ⊤) (sub : collar d.v Λ 23 ⊆ U) (ht : t ∈ Icc 0 10) :
    (∫ z in U, cost r t z) ≤ (∫ z in U, cost q t z) + 10 * |Sensors.limit P| * volume.real U := by
  refine compare (ledger r a) (ledger q b) hu fin
    (integral_congr_ae (initial_cost r q)).le ?_ ?_ ?_ (abs_nonneg _) ht
  · intro v hv
    filter_upwards [cells_agree r q sub hv,wave_agree r q pl sub hv] with z f g h
    simp only [cost,density,f h,g h]
  · intro v hv
    filter_upwards [cells_agree r q sub hv] with z f h
    simp only [losses,f h]
  intro v _
  filter_upwards with z
  exact (sub_le_self _ (loss_bounds r pm v z).1).trans
    ((loss_bounds q pm v z).2.trans (le_abs_self _))

end CollarEnergy
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
