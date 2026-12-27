/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancy

/-! # Weak-star compactness of bounded discrepancies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy
open scoped BoundedContinuousFunction

open Average (Spacetime)
open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S L C : ℝ} {a : ℕ → Space} {s : Sensors} {P : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {T : ℕ → ℝ} {f : ℕ → ℝ → Total}

abbrev phase (S L : ℝ) := (volume.restrict (slab S)).prod (Average.ν L)

theorem input (w : Sample T f S L C a s P F z g) (i : Fin 6) :
    Weak (phase S L) (fun n => Function.uncurry (aligned T F a z i n)) (Function.uncurry (g i)) := by
  let D := aligned T F a z i
  let B := |C|+|s.v.M|+1
  have p : 0 < B := by unfold B; positivity
  have m := w.observations.joint i
  have b (n) : ∀ᵐ x ∂phase S L, ‖Function.uncurry (D n) x‖ ≤ B := by
    filter_upwards [w.observations.box i n] with x h
    rw [Function.uncurry,Real.norm_of_nonneg h.1]
    unfold B
    linarith [h.2,le_abs_self s.v.M,abs_nonneg C]
  have mg := w.observations.meas i
  have bg : ∀ᵐ x ∂phase S L, ‖Function.uncurry (g i) x‖ ≤ B :=
    (w.observations.coarse i).mono fun _ h => h.trans
      (by unfold B; linarith [le_abs_self C,abs_nonneg s.v.M])
  intro u j
  have h (n) := j.mul_bdd (m n).aestronglyMeasurable (b n)
  have l := j.mul_bdd mg.aestronglyMeasurable bg
  unfold phase at *
  rw [integral_prod _ l]
  simp_rw [fun n => integral_prod _ (h n)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => (h n).integral_prod_left.aestronglyMeasurable) ?_
    (j.norm.integral_prod_left.mul_const B) ?_
  · filter_upwards with n
    filter_upwards [j.norm.prod_right_ae,Measure.ae_ae_of_ae_prod (b n)] with x hx hn
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hx.mul_const B)
    filter_upwards [hn] with y r
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left r (norm_nonneg _)
  filter_upwards [j.prod_right_ae,w.observations.moments i,
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (b n)),Measure.ae_ae_of_ae_prod bg]
      with x jx tx bx gx
  have t : Weak (Average.ν L) (fun n => D n x) (g i x) :=
    upgrade p (fun n => (m n).of_uncurry_left) bx mg.of_uncurry_left gx
      (fun ψ _ => tx ψ ψ.continuous)
  exact t _ jx

end Discrepancy

open Average (Spacetime)
open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S L C B : ℝ} {a : ℕ → Space} {s : Sensors} {P : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g A : Fin 6 → Spacetime → Space → ℝ} {T : ℕ → ℝ} {f : ℕ → ℝ → Total}

/-- Common subsequence for the six absolute differences. The tests may
be arbitrary integrable weights on the whole limiting slab. No compact
spatial window or time prefix enters the extraction. -/
theorem Sample.discrepancy (w : Sample T f S L C a s P F z g) (c : ∀ i, LimitBox B (A i)) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ m : Fin 6 → Spacetime → Space → ℝ, ∀ i,
      LimitBox (|C|+|s.v.M|+|B|) (m i) ∧
      (∀ x v, v ∉ closedBall 0 L → m i x v = 0) ∧
      (∀ᵐ y ∂Discrepancy.phase S L, |g i y.1 y.2-A i y.1 y.2| ≤ m i y.1 y.2) ∧
      Discrepancy.Weak (Discrepancy.phase S L)
        (fun n y => |aligned T F a z i (ι n) y.1 y.2 - A i y.1 y.2|)
        (Function.uncurry (m i)) := by
  let U := aligned T F a z
  let D := |C|+|s.v.M|+|B|
  let μ := Discrepancy.phase S L
  let V := fun i n (x : XP) => |U i n x.1 x.2-A i x.1 x.2|
  have mv (i n) : Measurable (V i n) :=
    ((w.observations.joint i n).sub (c i).1).norm
  have bv (i n) : ∀ᵐ x ∂μ, V i n x ∈ Icc 0 D := by
    filter_upwards [w.observations.box i n] with x h
    refine ⟨abs_nonneg _,?_⟩
    have l := (c i).2 x.1 x.2
    unfold V U D
    rw [abs_le]
    constructor <;> linarith [h.1,h.2,l.1,l.2,le_abs_self s.v.M,le_abs_self B,
      abs_nonneg C,abs_nonneg B,abs_nonneg s.v.M]
  obtain ⟨ι,hi,m,t⟩ := Discrepancy.six (by unfold D; positivity : 0 ≤ D) mv bv
  let M := fun i x => (closedBall (0:Space) L).indicator (fun p => m i (x,p))
  refine ⟨ι,hi,M,fun i => ?_⟩
  obtain ⟨mm,bm,tm⟩ := t i
  have eq : (Function.uncurry (M i)) =ᵐ[μ] m i := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_closedBall (x:=(0:Space)) (ε:=L)))] with y h
    exact indicator_of_mem h (fun p => m i (y.1,p))
  have mw : Measurable (Function.uncurry (M i)) :=
    mm.indicator (measurableSet_closedBall.preimage measurable_snd)
  have bound (x v) : M i x v ∈ Icc 0 D := by
    by_cases h : v ∈ closedBall (0:Space) L
    · rw [show M i x v = _ from indicator_of_mem h _]
      exact bm _
    rw [show M i x v = _ from indicator_of_notMem h _]
    exact ⟨le_rfl,by unfold D; positivity⟩
  refine ⟨⟨mw,bound⟩,fun x v h => indicator_of_notMem h _,?_,?_⟩
  · have a₁ : Discrepancy.Weak μ (fun n => Function.uncurry (U i (ι n))) (Function.uncurry (g i)) :=
      fun φ h => (Discrepancy.input w i φ h).comp hi.tendsto_atTop
    have dom := Discrepancy.dominance (C:=D) (A:=Function.uncurry (A i)) a₁ tm
      (fun n => w.observations.joint i (ι n))
    have l : ∀ᵐ x ∂μ, |g i x.1 x.2-A i x.1 x.2| ≤ m i x := by
      refine dom ?_ (c i).1 ?_ (w.bound i).1 ?_ mm ?_
      · intro n
        filter_upwards [w.observations.box i (ι n)] with x j
        rw [Function.uncurry,Real.norm_of_nonneg j.1]
        exact j.2.trans (by unfold D; linarith [le_abs_self s.v.M,abs_nonneg C,abs_nonneg B])
      · filter_upwards with x
        have q := (c i).2 x.1 x.2
        rw [Function.uncurry,Real.norm_of_nonneg q.1]
        exact q.2.trans (by unfold D; linarith [le_abs_self B,abs_nonneg C,abs_nonneg s.v.M])
      · exact (w.observations.coarse i).mono fun _ h =>
          h.trans (by unfold D; linarith [le_abs_self C,abs_nonneg s.v.M,abs_nonneg B])
      · exact ae_of_all _ fun x => (Real.norm_of_nonneg (bm x).1).le.trans (bm x).2
    filter_upwards [l,eq] with x h e
    exact h.trans_eq e.symm
  intro φ h
  rw [integral_congr_ae (show (fun x => φ x * Function.uncurry (M i) x) =ᵐ[μ]
    (fun x => φ x * m i x) from eq.mono fun _ e => congrArg (_ * ·) e)]
  exact tm φ h


namespace Discrepancy

theorem Weak.localize {X : Type} [MeasurableSpace X] {μ : Measure X}
    {U : ℕ → X → ℝ} {m : X → ℝ} (w : Weak μ U m)
    {s : Set X} (ms : MeasurableSet s) : Weak (μ.restrict s) U m := by
  intro φ h
  have t := w (s.indicator φ) ((integrable_indicator_iff ms).mpr h)
  have eq (f : X → ℝ) (x : X) : s.indicator φ x * f x = s.indicator (fun z => φ z*f z) x := by
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [eq,integral_indicator ms] using t

theorem Weak.prefix {ι : ℕ → ℕ} (w : Sample T f S L C a s P F z g)
    (hi : StrictMono ι) {i : Fin 6} {m : XP → ℝ} {V : Spacetime → Space → ℝ}
    (t : Weak (phase S L) (fun n y => |aligned T F a z i (ι n) y.1 y.2 - V y.1 y.2|) m)
    {A : ℝ} (h : A < S) :
    Weak (phase A L) (fun n y => |centered F a z i (ι n) y.1 y.2 - V y.1 y.2|) m := by
  let K := slab A ×ˢ closedBall (0:Space) L
  have ma : MeasurableSet (slab A) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have mk : MeasurableSet K := ma.prod measurableSet_closedBall
  have sub : K ⊆ slab S ×ˢ closedBall (0:Space) L :=
    fun _ e => ⟨⟨e.1.1,e.1.2.trans h⟩,e.2⟩
  have e : (phase S L).restrict K = phase A L := by
    rw [phase,phase,Average.ν,Measure.prod_restrict,Measure.prod_restrict,
      Measure.restrict_restrict mk,inter_eq_left.mpr sub]
  have v := t.localize mk
  rw [e] at v
  intro φ b
  refine (v φ b).congr' ?_
  filter_upwards [(w.mono.comp hi).tendsto_atTop.eventually (w.reach A h)] with n hn
  apply integral_congr_ae
  rw [phase,Average.ν,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem mk] with y hy
  have eq := aligned_eq (T:=T) (z:=z) (c:=a) (F:=F) (x:=y.1) (n:=ι n)
    ⟨hy.1.1,hy.1.2.trans_le hn⟩ i
  rw [eq]

end Discrepancy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
