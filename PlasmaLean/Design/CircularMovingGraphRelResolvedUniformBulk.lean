/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformFrames

/-! # From a slice estimate to local convergence without extracting angular moments -/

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
variable {a : Space} {L R : ℝ} {Y : Pulse.Exterior.Profile}
variable {A S C : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {B : ℕ → Space}
    {s : Rel.Transfer.Sensors} {par : Parameters} {g : Fin 6 → Spacetime → Space → ℝ}
    {H : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {X : Fin 6 → Spacetime → Space → ℝ} {U : ℝ → Cell}

theorem frames_slice (w : Frames τ f S L B s H z) (i : Fin 6) (n : ℕ)
    (reach : A ≤ τ (z n))
    (sq : ∀ t ∈ Icc 0 A, MemLp (⇑(f (z n) t)) 2 Species.ν)
    (v : ∀ t ∈ Icc 0 A, MemLp (⇑(U t)) 2 Species.μ)
    (eq : ∀ t ∈ Icc 0 A, ⇑(U t) =ᵐ[Species.μ] Pulse.Exterior.value Y t)
    (ex : ∀ᵐ x ∂volume.restrict (window A a R), ∀ᵐ p, X i x p = Y i (x.fst,p)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 A),
      (∫ x in ball a R, ∫ p, |aligned τ H B z i n (WithLp.toLp 2 (t,x)) p -
        X i (WithLp.toLp 2 (t,x)) p|^2 ∂Average.ν L) ≤
      phaseDistance (B (z n)) a R (f (z n) t) Y t := by
  have sub : Ioo (0:ℝ) A ⊆ Ioc 0 (τ (z n)) :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right reach)
  have m := read_rep (B (z n)) (fun i => w.represents i (z n))
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) m,ae_restrict_mem measurableSet_Ioo,
    Measure.ae_ae_of_ae_prod (window_preserves.quasiMeasurePreserving.ae ex)] with t h ht j
  have u := Ioo_subset_Icc_self ht
  refine le_trans (le_of_eq ?_) (one_slice (a:=a) (R:=R) (L:=L) (sq t u) (v t u) (eq t u) h i)
  apply integral_congr_ae
  filter_upwards [j] with x hx
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hx] with p hp
  rw [hp,aligned_eq (x:=WithLp.toLp 2 (t,x)) (show t ∈ Ioo 0 (τ (z n)) from
    Ioo_subset_Ioo_right reach ht)]
  rfl

end Discrepancy.Exterior

namespace Discrepancy.Flat
open Discrepancy.Exterior Discrepancy.Comparison GraphMetric
open Average (Spacetime)
open Rel.Kernel.Local.Reaction

variable {A S C L R : ℝ} {a : Space} {Y : Pulse.Exterior.Profile}
    {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {B : ℕ → Space}
    {s : Rel.Transfer.Sensors} {par : Parameters} {g : Fin 6 → Spacetime → Space → ℝ}
    {H : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {U : ℝ → Cell} {p : Rel.Kernel.Preparation} {D : Set Space}

theorem frames_bulk (w : Frames τ f S L B s H z) (i : Fin 6)
    (lt : A < S) (sub : D ⊆ ball a R)
    (sq : ∀ n t, t ∈ Icc 0 (τ n) → MemLp (⇑(f n t)) 2 Species.ν)
    (ref : ReferenceCell p s par A L Y U)
    {Z : ℕ → ℝ} (zero : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 A,
      phaseDistance (B (z n)) a R (f (z n) t) Y t ≤ Z n) :
    Bulk A L D (diff τ H B z Y i) := by
  let F := diff τ H B z Y i
  have m (n) : Measurable (F n) := (w.joint i n).sub
    ((ref.smooth i).continuous.measurable.comp
      (((WithLp.continuous_fst ..).measurable.comp measurable_fst).prodMk measurable_snd))
  have sub' : zone A D L ≤ coneMeasure A a R L :=
    Measure.prod_mono (Measure.restrict_mono (show sectionSet A D ⊆ window A a R from fun y hy => ⟨hy.1,sub hy.2⟩) le_rfl) le_rfl
  have le : coneMeasure A a R L ≤ phase S L :=
    Measure.prod_mono (Measure.restrict_mono (show window A a R ⊆ Pulse.slab S from fun _ h => Ioo_subset_Ioo_right lt.le h.1)
      le_rfl) le_rfl
  obtain ⟨M,b⟩ := (ref.compact i).exists_bound_of_continuous (ref.smooth i).continuous
  have ml (n) : MemLp (F n) 2 (coneMeasure A a R L) := by
    apply (memLp_const (s.v.M+M)).mono' (m n).aestronglyMeasurable
    filter_upwards [ae_mono le (w.box i n)] with x hx
    exact (norm_sub_le ..).trans (add_le_add
      ((Real.norm_of_nonneg hx.1).trans_le hx.2) (b _))
  refine ⟨m,fun n => ((ml n).integrable (by norm_num)).mono_measure sub',?_⟩
  let K := ∫ _ : XP, (1:ℝ)^2 ∂coneMeasure A a R L
  have lim := ((zero.const_mul (volume.real (Ioo 0 A))).mul_const K).sqrt
  simp only [mul_zero,zero_mul,Real.sqrt_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ lim
  filter_upwards [cost,w.mono.tendsto_atTop.eventually (w.reach A lt)] with n c hn
  have j := (ml n).integrable (by norm_num)
  apply le_trans (integral_mono_measure sub' (ae_of_all _ fun _ => abs_nonneg _) j.abs)
  apply Real.le_sqrt_of_sq_le
  have y := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (ml n).norm (memLp_const (1:ℝ))
  simp only [Real.norm_eq_abs,mul_one,sq_abs] at y
  refine y.trans (mul_le_mul_of_nonneg_right (square_patch (D:=F n)
    ((memLp_two_iff_integrable_sq (ml n).aestronglyMeasurable).mp (ml n)) ?_)
    (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [frames_slice (a:=a) (R:=R) (X:=fun i x p => Y i (x.fst,p)) w i n hn
    (fun _ h => sq _ _ (Icc_subset_Icc_right hn h)) ref.mem ref.agrees
    (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl),ae_restrict_mem measurableSet_Ioo] with t h ht
  simp only [sq_abs] at h
  exact h.trans (c t (Ioo_subset_Icc_self ht))

end Discrepancy.Flat
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
