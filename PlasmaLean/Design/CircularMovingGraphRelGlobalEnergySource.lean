/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyParticle

/-! # Spatial source integrals on the occupied phase cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S L C : ℝ} {a : ℕ → Space} {s : Sensors} {P' : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ}

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {τ ρ M N P R δ : ℕ → ℝ} {G : ℕ → ℝ → Cell → Cell}
    {src : ∀ n, Source q (τ n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ τ n} {D : ℕ → Flight.Field}
    {x : ℕ → Total} {Y : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (τ n)} {f : ℕ → ℝ → Total}
    {T : ℝ} {b₀ : Space} {h : ℕ → ℝ} {V : MaxwellGroup.State}


namespace Sample

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {R₀ : ℝ}
    (w : Sample τ f T L C (fun _ => 0) s P' F z g)
    (r : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) R₀ (x n) (Y n) (u n) (f n))

include w r
theorem global_source (A : Spacetime → Cell → ℝ) (vac : ∀ x, A x 0 = 0)
    (a : ∀ K : Set Spacetime, MeasurableSet K → volume K < ⊤ → K ⊆ slab T →
      StrongScalar (volume.restrict K)
        (fun n x => A x (familyOf L (aligned τ F (fun _ => 0) z) n x)) (fun x => A x (cellsOf L g x)))
    {d : ℝ} (pd : d ∈ Ico 0 T) :
    IntervalIntegrable (fun t => ∫ x, A (WithLp.toLp 2 (t,x)) (Transport.stateAt L g t x))
      volume 0 d ∧
    Tendsto (fun n => ∫ t in (0:ℝ)..d, ∫ x,
      A (WithLp.toLp 2 (t,x)) (atPoint (f (z n) t) x)) atTop
      (𝓝 (∫ t in (0:ℝ)..d, ∫ x, A (WithLp.toLp 2 (t,x)) (Transport.stateAt L g t x))) := by
  let K : Set Spacetime := slab d ∩ {x | x.snd ∈ closedBall 0 (R₀+T)}
  have mk : MeasurableSet K := (measurableSet_Ioo.preimage
    (WithLp.continuous_fst _ _ _).measurable).inter
    (measurableSet_closedBall.preimage (WithLp.continuous_snd _ _ _).measurable)
  have fk : volume K < ⊤ := by
    have e : K ⊆ WithLp.toLp 2 '' (Icc (0:ℝ) d ×ˢ closedBall (0:Space) (R₀+T)) :=
      fun x h => ⟨(x.fst,x.snd),⟨Ioo_subset_Icc_self h.1,h.2⟩,rfl⟩
    exact (measure_mono e).trans_lt
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous).measure_lt_top
  have b := a K mk fk (fun _ h => Ioo_subset_Ioo_right pd.2.le h.1)
  let G := fun (t : ℝ) (x : Space) => A (WithLp.toLp 2 (t,x)) (Transport.stateAt L g t x)
  have j := patch_integral (g := G) pd.1 mk (show K ⊆ slab d from inter_subset_left)
    b.limit (.of_forall fun _ => .of_forall fun _ => rfl)
  have e : (fun t => ∫ x, Rel.Kernel.Local.Reaction.patch K G t x) =ᵐ[volume.restrict (Ioc 0 d)] fun t => ∫ x, G t x := by
    have l : ∀ᵐ t ∂volume, t ≠ d := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae l,
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right pd.2.le) le_rfl)
        (w.spatial_fixed (R := R₀) r)] with t h n o
    apply integral_congr_ae
    filter_upwards [o] with x j
    by_cases hx : x ∈ closedBall (0:Space) (R₀+T)
    · exact indicator_of_mem (show WithLp.toLp 2 (t,x) ∈ K from
        ⟨⟨h.1,lt_of_le_of_ne h.2 n⟩,hx⟩) _
    rw [Rel.Kernel.Local.Reaction.patch,indicator_of_notMem (show WithLp.toLp 2 (t,x) ∉ K from fun v => hx v.2)]
    simp only [G,Transport.stateAt,j hx,vac]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le pd.1).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le pd.1).mp j.2.1).congr_fun_ae e),?_⟩
  change Tendsto _ _ (𝓝 (∫ t in (0:ℝ)..d, ∫ x, G t x))
  rw [intervalIntegral.integral_of_le pd.1,← integral_congr_ae e,
    ← intervalIntegral.integral_of_le pd.1,j.2.2]
  refine (w.tested p mk A vac b).congr' ?_
  filter_upwards [w.mono.tendsto_atTop.eventually (w.reach d pd.2)] with n l
  refine Eq.trans ?_ (congrArg (fun d => ∫ t in (0:ℝ)..d, ∫ x,
    A (WithLp.toLp 2 (t,x)) (atPoint (f (z n) t) x)) (min_eq_right l))
  apply interval_cut (p (z n)) pd.1
  · intro t i
    apply integral_congr_ae
    filter_upwards [fiber_zero ((r (z n)).location t ⟨i.1.le,i.2.le.trans l⟩).1] with x off
    simp only [Rel.Kernel.Local.Reaction.patch,add_zero]
    by_cases hx : x ∈ closedBall (0:Space) (R₀+T)
    · exact indicator_of_mem (show WithLp.toLp 2 (t,x) ∈ K from ⟨i,hx⟩) _
    have y : x ∉ closedBall (0:Space) (R₀+t) := fun m => hx
      (closedBall_subset_closedBall (add_le_add_right (i.2.trans pd.2).le R₀) m)
    rw [indicator_of_notMem (show WithLp.toLp 2 (t,x) ∉ K from fun v => hx v.2),off y,vac]
  intro t i
  apply integral_eq_zero_of_ae
  filter_upwards with x
  rw [Rel.Kernel.Local.Reaction.patch,indicator_of_notMem
    (show WithLp.toLp 2 (t,x) ∉ K from fun a => (not_lt.mpr i) a.1.2)]
  rfl

theorem global_loss (b : Calibrated) {d : ℝ} (pd : d ∈ Ico 0 T) :
    IntervalIntegrable (fun t => ∫ x, localLoss s b P' (Transport.stateAt L g t x)) volume 0 d ∧
    Tendsto (fun n => ∫ t in (0:ℝ)..d, ∫ x, localLoss s b P' (atPoint (f (z n) t) x)) atTop
      (𝓝 (∫ t in (0:ℝ)..d, ∫ x, localLoss s b P' (Transport.stateAt L g t x))) := by
  refine global_source w r (fun _ => localLoss s b P') (fun _ => vacuum_loss _ _ _) ?_ pd
  intro K _ fk sub
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  exact (w.regional.subset sub).removed b

theorem global_law (b : Calibrated) {d : ℝ} (pd : d ∈ Ico 0 T) {φ : Species.Momentum → ℝ}
    (c : ∀ i, Continuous (fun x => φ (i,x))) :
    let law := fun v => ∫ y, s.law b P' v y * φ y ∂Species.μ
    IntervalIntegrable (fun t => ∫ x, law (Transport.stateAt L g t x)) volume 0 d ∧
    Tendsto (fun n => ∫ t in (0:ℝ)..d, ∫ x, law (atPoint (f (z n) t) x)) atTop
      (𝓝 (∫ t in (0:ℝ)..d, ∫ x, law (Transport.stateAt L g t x))) := by
  refine global_source w r (fun _ v => ∫ y, s.law b P' v y * φ y ∂Species.μ)
    (fun _ => by simp [vacuum_law]) ?_ pd
  intro K _ fk sub
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  exact (w.regional.subset sub).law b (LabTest.fixed c)

end Sample
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
