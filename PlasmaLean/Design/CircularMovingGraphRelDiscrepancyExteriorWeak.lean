/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorSlice
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFiber
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySample
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCells
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient

/-! # Identification of the exterior discrepancy -/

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

open Pulse.Discrepancy.Comparison GraphMetric.PlanarCap
variable {a b : Space} {L R t : ℝ} {w : Total} {V : Cell} {Y : Pulse.Exterior.Profile}
    {F : Comparison.Profile}

variable {A S : ℝ}

abbrev coneMeasure (A : ℝ) (a : Space) (R L : ℝ) :=
  (volume.restrict (window A a R)).prod (Average.ν L)

instance cone_finite (A : ℝ) (a : Space) (R L : ℝ) : IsFiniteMeasure (coneMeasure A a R L) := by
  obtain ⟨K,m,j⟩ := window_compact A a R
  have : IsFiniteMeasure (volume.restrict (window A a R)) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset j m.measure_lt_top.ne)
  have : IsFiniteMeasure (Average.ν L) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  infer_instance

theorem weak_patch {g : XP → ℝ} {D : ℕ → XP → ℝ}
    (le : A ≤ S) (h : Weak (phase S L) D g) :
    Tendsto (fun n => ∫ x, D n x ∂coneMeasure A a R L) atTop
      (𝓝 (∫ x, g x ∂coneMeasure A a R L)) := by
  let W := window A a R ×ˢ (univ : Set Space)
  have m : MeasurableSet W := window_meas.prod MeasurableSet.univ
  have r : (phase S L).restrict W = coneMeasure A a R L := by
    have sub : window A a R ⊆ Pulse.slab S := fun _ h => Ioo_subset_Ioo_right le h.1
    rw [phase,← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict window_meas,
      inter_eq_left.mpr sub]
  have i : IntegrableOn (fun _ : XP => (1:ℝ)) W (phase S L) := by
    rw [IntegrableOn,r]
    exact integrable_const _
  have e (f : XP → ℝ) : (∫ x, W.indicator (fun _ => (1:ℝ)) x * f x ∂phase S L) =
      ∫ x, f x ∂coneMeasure A a R L := by
    rw [← r,← integral_indicator m]
    apply integral_congr_ae
    filter_upwards with x
    by_cases b : x ∈ W <;> simp [b]
  simpa only [e] using h _ (i.integrable_indicator m)

theorem square_patch {D : XP → ℝ} (i : Integrable (fun x => D x ^ 2) (coneMeasure A a R L))
    {Z : ℝ} (cost : ∀ᵐ t ∂volume.restrict (Ioo 0 A),
      (∫ x in ball a R, ∫ p, D (WithLp.toLp 2 (t,x),p)^2 ∂Average.ν L) ≤ Z) :
    (∫ y, D y ^ 2 ∂coneMeasure A a R L) ≤ volume.real (Ioo 0 A) * Z := by
  have im := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph.measurableEmbedding
  have j := (window_preserves.integrable_comp_emb im).mpr i.integral_prod_left
  rw [coneMeasure,integral_prod _ i,← window_preserves.integral_comp im ]
  erw [integral_prod _ j,
    ← smul_eq_mul,← setIntegral_const]
  exact integral_mono_ae j.integral_prod_left (integrableOn_const measure_Ioo_lt_top.ne) cost

theorem weak_zero {g : XP → ℝ} {B : ℝ} {D : ℕ → XP → ℝ} {Z : ℕ → ℝ}
    (le : A ≤ S) (h : Weak (phase S L) D g)
    (mg : Measurable g) (bg : ∀ x, g x ∈ Icc 0 B)
    (m : ∀ n, Measurable (D n))
    (b : ∀ n, ∀ᵐ y ∂phase S L, ‖D n y‖ ≤ B)
    (z : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Ioo 0 A),
      (∫ x in ball a R, ∫ p, D n (WithLp.toLp 2 (t,x),p)^2 ∂Average.ν L) ≤ Z n) :
    g =ᵐ[coneMeasure A a R L] 0 := by
  have sub : window A a R ⊆ Pulse.slab S := fun _ h => Ioo_subset_Ioo_right le h.1
  have d : coneMeasure A a R L ≤ phase S L :=
    Measure.prod_mono (Measure.restrict_mono sub le_rfl) le_rfl
  have g' := Integrable.of_bound (μ:=coneMeasure A a R L) mg.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (bg x).1]; exact (bg x).2)
  apply (integral_eq_zero_iff_of_nonneg (fun x => (bg x).1) g').mp
  have j := (weak_patch (a:=a) (R:=R) le h).pow 2
  have u := (z.const_mul (volume.real (Ioo 0 A))).mul_const
    (∫ _ : XP, (1:ℝ)^2 ∂coneMeasure A a R L)
  simp only [mul_zero,zero_mul] at u
  suffices (∫ x, g x ∂coneMeasure A a R L)^2 ≤ 0 by nlinarith
  apply le_of_tendsto_of_tendsto j u
  filter_upwards [cost] with n c
  have ml : MemLp (D n) 2 (coneMeasure A a R L) :=
    (memLp_const B).mono' (m n).aestronglyMeasurable (ae_mono d (b n))
  have v := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ml (memLp_const (1:ℝ))
  simp only [mul_one] at v
  exact v.trans (mul_le_mul_of_nonneg_right
    (square_patch ((memLp_two_iff_integrable_sq ml.aestronglyMeasurable).mp ml) c)
    (integral_nonneg fun _ => sq_nonneg _))
variable {C : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {B : ℕ → Space}
    {s : Rel.Transfer.Sensors} {par : Parameters} {g : Fin 6 → Spacetime → Space → ℝ}
    {H : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {X : Fin 6 → Spacetime → Space → ℝ} {U : ℝ → Cell}


theorem sample_zero (w : Sample τ f S L C B s par H z g) (i : Fin 6)
    (lt : A < S) {ι : ℕ → ℕ} (l : StrictMono ι)
    (sq : ∀ n t, t ∈ Icc 0 (τ n) → MemLp (⇑(f n t)) 2 Species.ν)
    (v : ∀ t ∈ Icc 0 A, MemLp (⇑(U t)) 2 Species.μ)
    (eq : ∀ t ∈ Icc 0 A, ⇑(U t) =ᵐ[Species.μ] Pulse.Exterior.value Y t)
    (ex : ∀ᵐ x ∂volume.restrict (window A a R), ∀ᵐ p, X i x p = Y i (x.fst,p))
    {C' : ℝ} (xb : LimitBox C' (X i))
    {M : Spacetime → Space → ℝ} (mb : LimitBox (|C|+|s.v.M|+|C'|) M)
    (wk : Weak (phase S L)
      (fun n y => |aligned τ H B z i (ι n) y.1 y.2 - X i y.1 y.2|) (Function.uncurry M))
    {Z : ℕ → ℝ} (zero : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 A,
      phaseDistance (B (z n)) a R (f (z n) t) Y t ≤ Z n) :
    (Function.uncurry M) =ᵐ[coneMeasure A a R L] 0 := by
  apply weak_zero lt.le wk mb.1 (fun x => mb.2 _ _) _ _ (zero.comp l.tendsto_atTop)
  · filter_upwards [l.tendsto_atTop.eventually cost,
      (w.mono.comp l).tendsto_atTop.eventually (w.reach A lt)] with n c hn
    filter_upwards [sample_slice w i (ι n) hn
      (fun _ h => sq _ _ (Icc_subset_Icc_right hn h)) v eq ex,
      ae_restrict_mem measurableSet_Ioo] with t h ht
    exact h.trans (c _ (Ioo_subset_Icc_self ht))
  · exact fun n => ((w.observations.joint i (ι n)).sub xb.1).norm
  intro n
  filter_upwards [w.observations.box i (ι n)] with x hx
  rw [Real.norm_eq_abs,abs_abs,abs_le]
  have hy := xb.2 x.1 x.2
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,le_abs_self s.v.M,le_abs_self C',abs_nonneg C]

end Discrepancy.Exterior
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
