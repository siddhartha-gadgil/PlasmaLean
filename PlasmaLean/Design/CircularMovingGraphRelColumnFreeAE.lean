/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFree

/-! # Localization of the planar free fields off the wavefronts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T R W : ℝ} {H : ℝ → Space} {Hm Hp : Space}

abbrev freeSlab (T R : ℝ) := Icc (0:ℝ) T ×ˢ closedBall (0:Space) (R+T)

def incoming (H : ℝ → Space) (z : ℝ × Space) : Space × Space :=
  (Planar.Line.electric H 0 (z.1,⟪z.2,axis⟫),Planar.Line.magnetic H 0 (z.1,⟪z.2,axis⟫))

theorem front_null :
    ∀ᵐ z : ℝ × Space, ⟪z.2,axis⟫ - z.1 ≠ 0 ∧ ⟪z.2,axis⟫ + z.1 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  suffices h : ∀ᵐ z : Space × ℝ ∂volume.prod volume, ⟪z.1,axis⟫ - z.2 ≠ 0 ∧ ⟪z.1,axis⟫ + z.2 ≠ 0 from
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · filter_upwards with x
    have g (y : ℝ) : ∀ᵐ t : ℝ, t ≠ y := by simp [ae_iff]
    filter_upwards [g ⟪x,axis⟫,g (-⟪x,axis⟫)] with t a b
    exact ⟨fun h => a (by linarith),fun h => b (by linarith)⟩
  exact ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)).measurableSet

variable {k : ℕ → MaxwellGroup.Kernel} {h : ℕ → ℝ}

theorem incoming_ae (v : MemLp (traceField axis W H) 2 volume)
    (e : ∀ z, H z = if z < 0 then Hm else Hp)
    (u : ∀ n, (k n).UnitAt (h n)) (l : Tendsto h atTop (𝓝 0)) (hw : R+2*T < W) :
    ∀ᵐ z ∂volume.restrict (freeSlab T R), ∀ᶠ n in atTop,
      incoming (profile (k n) (RelBackground.coilState v)) z = incoming H z := by
  filter_upwards [ae_restrict_of_ae front_null,ae_restrict_mem
    (measurableSet_Icc.prod measurableSet_closedBall)] with z j hz
  filter_upwards [l.eventually (gt_mem_nhds (abs_pos.mpr j.1)),
    l.eventually (gt_mem_nhds (abs_pos.mpr j.2)),
    l.eventually (gt_mem_nhds (sub_pos.mpr hw))] with n a b c
  have y := free_step v e (u n) (by linarith : R+2*T+h n ≤ W) hz.1 hz.2 a.le b.le
  exact Prod.ext y.1 y.2

theorem incoming_meas (j : Measurable H) : Measurable (incoming H) := by
  let f := fun z : Space × Space =>
    (Planar.Line.recoverE (z.1 1) (-z.2 1) (-z.1 0) (z.2 0) 0,
     Planar.Line.recoverB (z.1 1) (-z.2 1) (-z.1 0) (z.2 0))
  have cf : Continuous f := by
    unfold f Planar.Line.recoverE Planar.Line.recoverB
    apply Continuous.prodMk
    all_goals
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp <;> fun_prop
  have eq : incoming H = f ∘ (fun z : ℝ × Space =>
      (H (⟪z.2,axis⟫ - z.1),H (⟪z.2,axis⟫ + z.1))) := by
    ext z <;> simp [incoming,Planar.Line.electric,Planar.Line.magnetic,Planar.Line.p₀,Planar.Line.p₁,
      Planar.Line.m₀,Planar.Line.m₁,Planar.Line.normal,Planar.Line.mode,Planar.Line.driven,f]
  rw [eq]
  exact cf.measurable.comp ((j.comp (by fun_prop)).prodMk (j.comp (by fun_prop)))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
