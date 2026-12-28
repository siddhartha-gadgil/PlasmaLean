/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorAgreement
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCells
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient

/-! # Zero field discrepancy on homogeneous exterior patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy.Exterior
open Column Column.Sheet Column.Change Wedge.Remove
open Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Average (Spacetime)
open Transport

variable (c : Coordinates) {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {R A : ℝ} {a : Space} {U : Spacetime → Values} {V : MaxwellGroup.State}
    {B : Space → Space} {G : ℝ → MaxwellGroup.State} {Y : Pulse.Exterior.Profile}
    {v : ℝ → Cell}

def Quiet (a : Space) (R A : ℝ) (v : ℝ → Cell) :=
   ∀ᵐ x ∂volume.restrict (window A a R),
      cellsOf L (linePhase r.b r.g) (c.normalPoint x) = v x.fst ∧
      signalE r (c.normalPoint x) = 0 ∧ signalB r (c.normalPoint x) = H (c.axial x.snd)

theorem quiet_of_side (p : ℝ × ℝ → Prop) (le : A ≤ T)
    (side : ∀ᵐ z ∂Planar.slab T, p z →
      cellsOf L (linePhase r.b r.g) z = v z.1 ∧
      Line.electric H (Kinetic.current e L (linePhase r.b r.g)) z = 0 ∧
      Line.magnetic H (Kinetic.current e L (linePhase r.b r.g)) z = H z.2)
    (cover : ∀ t ∈ Ioo 0 A, ∀ x ∈ ball a R, p (t,c.axial x)) :
    Quiet c r a R A v := by
  have sub : window A a R ⊆ Pulse.slab T :=
    fun _ h => Ioo_subset_Ioo_right le h.1
  have b := Measure.restrict_mono sub (le_refl (volume : Measure Spacetime))
  filter_upwards [ae_mono b (c.normal_ae side),ae_mono b (c.normal_ae r.solution.identify),
    ae_restrict_mem window_meas] with x h j k
  obtain ⟨cell,i,m⟩ := h (cover _ k.1 _ k.2)
  let J := Kinetic.current e L (linePhase r.b r.g)
  rw [(Line.split H J _).1] at i
  rw [(Line.split H J _).2] at m
  unfold signalE signalB
  rw [j]
  exact ⟨cell,i,m⟩

theorem quiet_phase (q : Quiet c r a R A v)
    (eq : ∀ t ∈ Icc 0 A, ⇑(v t) =ᵐ[Species.μ] Pulse.Exterior.value Y t)
    (rad : Pulse.Exterior.Radial Y) (i : Fin 6) :
    ∀ᵐ x ∂volume.restrict (window A a R), ∀ᵐ p, c.phase r i x p = Y i (x.fst,p) := by
  filter_upwards [q,ae_restrict_mem window_meas] with x hx h
  have j := c.slot_ae r x i
  rw [hx.1] at j
  have u := species_ae (eq x.fst (Ioo_subset_Icc_self h.1)) i
  filter_upwards [j,rotate_slot c.O (v x.fst) i,c.O.measurePreserving.quasiMeasurePreserving.ae u]
    with y hy t g
  exact hy.trans (t.trans (g.trans (rad i _ _ _ (c.O.norm_map y))))

theorem quiet_gap (q : Quiet c r a R A v)
    (mu : Measurable U)
    (eq : ∀ᵐ t ∂volume.restrict (Ioo 0 A), ∀ᵐ x ∂volume.restrict (ball a R),
      U (WithLp.toLp 2 (t,x)) = pair (forced V (fun s => -G s) t) B x)
    (wave : ∀ t ∈ Icc 0 A, ⇑(forced V (fun s => -G s) t) =ᵐ[volume.restrict (ball a R)] ⇑V)
    (launch : ∀ᵐ x ∂volume.restrict (ball a R), readE (V x) = 0 ∧
      readB (V x) + B x = c.O.symm (H (c.axial x))) :
    ∀ᵐ x ∂volume.restrict (window A a R), fieldGap c r U x = 0 := by
  have mp := window_preserves (A:=A) (b:=a) (r:=R)
  rw [← mp.map_eq,ae_map_iff mp.measurable.aemeasurable
    (measurableSet_eq_fun (gap_meas c r mu) measurable_const)]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    ((gap_meas c r mu).comp mp.measurable) measurable_const)).mpr
  filter_upwards [eq,Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae q),
    ae_restrict_mem measurableSet_Ioo] with t ht ht' p
  filter_upwards [ht,ht',wave t (Ioo_subset_Icc_self p),launch] with x hx hz hw hl
  change fieldGap c r U (WithLp.toLp 2 (t,x)) = 0
  unfold fieldGap
  rw [hx]
  change ‖readE (forced V (fun s => -G s) t x) - c.O.symm (signalE r (c.normalPoint (WithLp.toLp 2 (t,x))))‖ +
    ‖readB (forced V (fun s => -G s) t x) + B x - c.O.symm (signalB r (c.normalPoint (WithLp.toLp 2 (t,x))))‖ = 0
  rw [hw,hl.1,hl.2,hz.2.1,hz.2.2]
  simp

theorem launch_eq {F : Space → Space}
    (w : ∀ᵐ x ∂volume.restrict (ball a R), V x = MaxwellGroup.magnetic (F x))
    (h : ∀ x ∈ ball a R, H (c.axial x) = c.O (F x + B x)) :
    ∀ᵐ x ∂volume.restrict (ball a R), readE (V x) = 0 ∧
      readB (V x) + B x = c.O.symm (H (c.axial x)) := by
  filter_upwards [w,ae_restrict_mem measurableSet_ball] with x g m
  rw [g,RelBackground.read_electric,RelBackground.read_magnetic,h x m,c.O.symm_apply_apply]
  exact ⟨rfl,rfl⟩
end Discrepancy.Exterior
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
