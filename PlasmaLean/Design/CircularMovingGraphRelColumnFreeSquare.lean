/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFreeAE

/-! # Localization of the planar free fields off the wavefronts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T R W : ℝ} {H : ℝ → Space} {Hm Hp : Space}

theorem step_incident (e : ∀ z, H z = if z < 0 then Hm else Hp) :
    Planar.Line.Incident H (max ‖Hm‖ ‖Hp‖) := by
  constructor
  · rw [funext e]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  intro z
  rw [e]
  split
  · exact le_max_left _ _
  exact le_max_right _ _

def waveError (U H : ℝ → Space) (z : ℝ × Space) :=
  ‖(incoming U z).1 - (incoming H z).1‖^2 +
    ‖(incoming U z).2 - (incoming H z).2‖^2

theorem error_meas {U : ℝ → Space} (a : Measurable U) (b : Measurable H) :
    Measurable (waveError U H) := by
  have x := incoming_meas a
  have y := incoming_meas b
  exact ((x.fst.sub y.fst).norm.pow_const 2).add ((x.snd.sub y.snd).norm.pow_const 2)

theorem error_bound {U : ℝ → Space} {D : ℝ} (a : Planar.Line.Incident U D)
    (b : Planar.Line.Incident H D) (z : ℝ × Space) :
    ‖waveError U H z‖ ≤ (D+D)^2 + (D+D)^2 := by
  have c := Planar.Kinetic.incident_bound a (z.1,⟪z.2,axis⟫)
  have d := Planar.Kinetic.incident_bound b (z.1,⟪z.2,axis⟫)
  unfold waveError incoming
  rw [Real.norm_of_nonneg (by positivity)]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add c.1 d.1)) _)
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add c.2 d.2)) _)

/-- The two free fields converge strongly on the full space-time cylinder. -/
theorem incoming_square {k : ℕ → MaxwellGroup.Kernel} {h : ℕ → ℝ}
    (v : MemLp (traceField axis W H) 2 volume)
    (e : ∀ z, H z = if z < 0 then Hm else Hp)
    (u : ∀ n, (k n).UnitAt (h n)) (l : Tendsto h atTop (𝓝 0)) (hw : R+2*T < W) :
    let Z := fun n => profile (k n) (RelBackground.coilState v)
    (∀ n, IntegrableOn (waveError (Z n) H) (freeSlab T R)) ∧
    Tendsto (fun n => ∫ z in freeSlab T R, waveError (Z n) H z) atTop (𝓝 0) := by
  intro Z
  let D := max ‖Hm‖ ‖Hp‖
  have a := step_incident e
  have b (n) : Planar.Line.Incident (Z n) D :=
    ⟨(profile_cont _ _).measurable,profile_bound v (u n) a.2⟩
  have j : IntegrableOn (fun _ : ℝ × Space => (D+D)^2+(D+D)^2) (freeSlab T R) :=
    integrableOn_const (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne
  have m n := (error_meas (b n).1 a.1).aestronglyMeasurable
    (μ:=volume.restrict (freeSlab T R))
  have g n := ae_of_all (volume.restrict (freeSlab T R)) (error_bound (b n) a)
  refine ⟨fun n => Integrable.mono' j (m n) (g n),?_⟩
  have y : ∀ᵐ z ∂volume.restrict (freeSlab T R),
      Tendsto (fun n => waveError (Z n) H z) atTop (𝓝 ((fun _ => (0:ℝ)) z)) := by
    filter_upwards [incoming_ae v e u l hw] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    simp [waveError,Z,hn]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ m j g y

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
