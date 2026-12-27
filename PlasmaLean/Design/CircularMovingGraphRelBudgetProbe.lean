/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildNet

/-! # Kinetic balances on the actual smoothed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

abbrev Weight := Fin 6 → ℝ × Point → ℝ

def eval (φ : Weight) (t : ℝ) (z : Phase) : ℝ := φ z.2.1 (t,z.1,z.2.2)

def moment (φ : Weight) (t : ℝ) (w : Total) : ℝ := ∫ z, w z * eval φ t z ∂ν

structure Test (φ : Weight) : Prop where
  cont : ∀ i, Continuous (φ i)
  supp : ∀ i, HasCompactSupport (φ i)

namespace Test
variable {φ : Weight} (r : Test φ)
include r

theorem eval_cont (t : ℝ) : Continuous (eval φ t) := by
  rw [continuous_iff_continuousAt]
  intro z
  have c := (r.cont z.2.1).comp
    (show Continuous (fun y : Phase => (t,y.1,y.2.2)) by fun_prop)
  exact c.continuousAt.congr
    (((continuous_snd.fst : Continuous (fun y : Phase => y.2.1)).continuousAt.eventually
      ((isOpen_discrete {z.2.1}).mem_nhds rfl)).mono fun y h => by
        simp only [eval,show y.2.1 = z.2.1 from h,Function.comp_apply])

theorem bound : ∃ C : ℝ, ∀ t z, ‖(eval φ t z : ℂ)‖ ≤ C := by
  choose d b using fun i => (r.supp i).exists_bound_of_continuous (r.cont i)
  refine ⟨‖d‖,fun t z => ?_⟩
  rw [Complex.norm_real]
  exact (b _ _).trans ((le_abs_self _).trans (norm_le_pi_norm d z.2.1))

def obs (t : ℝ) : Probe :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (eval φ t z : ℂ))
    (Complex.continuous_ofReal.comp (r.eval_cont t)) _ (r.bound.choose_spec t)

theorem reg : RegularProbe r.obs := by
  refine ⟨r.bound,fun z => Complex.continuous_ofReal.comp
    ((r.cont z.2.1).comp (continuous_id.prodMk continuous_const))⟩

theorem probe_eq (t : ℝ) (w : Total) : probe (r.obs t) w = ↑(moment φ t w) := by
  rw [probe_apply,moment,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  change w z • (eval φ t z : ℂ) = _
  rw [Complex.real_smul,Complex.ofReal_mul]

theorem continuous_moment {f : ℝ → Total} (hf : Continuous f) :
    Continuous (fun t => moment φ t (f t)) := by
  have c := r.reg.joint.comp (continuous_id.prodMk hf)
  change Continuous (fun t => probe (r.obs t) (f t)) at c
  simp_rw [r.probe_eq] at c
  exact Complex.continuous_re.comp c

end Test

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D B : Flight.Field)

def stream (φ : Weight) : Weight := fun i z =>
  fderiv ℝ (φ i) z (1,Flight.force (m i) (q i) D B z.1 z.2)

theorem stream_test {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i))
    (k : ∀ i, HasCompactSupport (φ i)) (pos : ∀ i, 0 < m i) :
    Test (stream m q D B φ) := by
  constructor
  · intro i
    have d := D.cont.comp (show Continuous (fun z : ℝ × Point => (z.1,z.2.1)) by fun_prop)
    have b := B.cont.comp (show Continuous (fun z : ℝ × Point => (z.1,z.2.1)) by fun_prop)
    have v := (V_smooth (pos i)).continuous.comp
      (show Continuous (fun z : ℝ × Point => z.2.2) by fun_prop)
    exact ((c i).continuous_fderiv one_ne_zero).clm_apply (continuous_const.prodMk
      (v.prodMk ((d.add (continuous_cross.comp (v.prodMk b))).const_smul (q i))))
  intro i
  apply HasCompactSupport.of_support_subset_isCompact ((k i).fderiv ℝ).isCompact
  intro x hx
  by_contra h
  exact hx (by simp [stream,image_eq_zero_of_notMem_tsupport h])

theorem test_derivative {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i))
    (k : ∀ i, HasCompactSupport (φ i)) (s : ℝ) (z : Phase) (t : ℝ) :
    HasDerivAt (fun u => (Test.obs (φ := φ) ⟨fun i => (c i).continuous,k⟩ u)
        (Species.run m q pm D B s u z))
      ((stream_test m q D B c k pm).obs t (Species.run m q pm D B s t z)) t := by
  let d := lorentz (q z.2.1) D B (pm z.2.1)
  have a := (hasDerivAt_id' t).prodMk (d.ode s t (z.1,z.2.2))
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (((c z.2.1).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t a)

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
