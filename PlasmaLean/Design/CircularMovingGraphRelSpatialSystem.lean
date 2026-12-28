/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialSlot

/-! # Restoring all four thermal equations from the physical Maxwell law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
variable {W : Set Space} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {K L M R N D ε : ℝ}
    {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {G : Total} {w : ℝ → Space → Cell}
    (d : Observed W U H J K) (f : Profiles b P w M N D)
    (pd : 0 < D) (sg : Singular D rate)
    (r : Every.Traces b P masses (charges (chargeUnit ε)) rate 10 L R M g G U H J w)

/-- The actual four thermal equations on the SI measurement region. -/
def system : SI.System W where
  u := fun i => (normalized d f pd sg (chargeUnit ε) i.castSucc.castSucc).si W
    ((linked d f pd sg r i.castSucc.castSucc).equation (G := G) r.trace)
  E := fun t x => electricUnit ε • d.E t (back x)
  B := fun t x => magneticUnit ε • d.B t (back x)
  ν := fun i => rate i.castSucc.castSucc
  velocity := by
    intro i
    funext p
    exact (si_speed i p).symm
  acceleration := by
    intro i t x p
    exact (acceleration ε i (d.E t (back x)) (d.B t (back x)) p).symm
  scattering := fun _ _ _ => rfl

theorem Matches.units {R : ℝ} {i : Fin 6} {u : Species.Momentum → ℝ} {a : Space → ℝ}
    (h : Matches R i u a) :
    Matches R i (fun y => 10^20 * u y) (fun p => (10^20:ℝ) • a p) := by
  filter_upwards [h] with p hp
  rw [hp]
  by_cases k : p ∈ ball (0:Space) R <;> simp [k]

theorem thermal : Thermal (system d f pd sg r) b P w :=
  ⟨fun i t x => (f.phase i.castSucc.castSucc t (back x)).units,
    fun i t x => (f.source i.castSucc.castSucc t (back x)).units⟩

theorem slot_R (i) : ((system d f pd sg r).u i).R = D := rfl

theorem slot_M (i) : ((system d f pd sg r).u i).M =
    10^20 * ceiling M N K (chargeUnit ε) i.castSucc.castSucc := rfl

theorem system_E (t x) : (system d f pd sg r).E t x =
    electricUnit ε • d.E t (back x) := rfl

theorem system_B (t x) : (system d f pd sg r).B t x =
    magneticUnit ε • d.B t (back x) := rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
