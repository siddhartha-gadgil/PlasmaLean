/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapDynamicsFixed

/-! # Propagation of spatial vacuum to the weak solution -/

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
    {T : ℝ} {b₀ : Space} {r : ℝ} {h : ℕ → ℝ} {V : MaxwellGroup.State}


namespace Sample

theorem cell_zero {v : ℕ → Cell} {u : Cell} (l : CellLimit P' s L v u)
    (e : ∀ᶠ n in atTop, v n = 0) : u = 0 := by
  have g : Tendsto (fun n => integralTest (fun _ => 1) (v n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [e] with n w
    rw [w,integralTest]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y h
    rw [h,Pi.zero_apply,zero_mul]
  have d : integralTest (fun _ => 1) u = 0 :=
    tendsto_nhds_unique (l.whole (φ := fun _ => 1) (fun _ => continuous_const)) g
  apply norm_eq_zero.mp
  rw [L1.norm_eq_integral_norm,← d,integralTest]
  apply integral_congr_ae
  filter_upwards [l.limit.box] with y b
  rw [Real.norm_of_nonneg b.1,mul_one]

theorem fiber_zero {w : Total} {B : Set Space}
    (h : ∀ᵐ z ∂ν, z.1 ∉ B → w z = 0) :
    ∀ᵐ x : Space, x ∉ B → atPoint w x = 0 := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top w,
    Measure.ae_ae_of_ae_prod h] with x e d a
  apply Lp.ext
  filter_upwards [e,d,Lp.coeFn_zero ℝ 1 Species.μ] with y p g i
  exact (p.trans (g a)).trans i.symm

/-- A moving point outside the entire particle cone for all sufficiently
large indices has zero limiting phase density. -/
theorem spatial (w : Sample τ f T L C a s P' F z g)
    (r : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (R n) (x n) (Y n) (u n) (f n)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y : Space,
      (∀ᶠ n in atTop, y + a (z n) ∉ closedBall 0 (R (z n)+t)) →
        cellsOf L g (WithLp.toLp 2 (t,y)) = 0 := by
  have mk : MeasurableSet (slab T) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have e := ae_all_iff.mpr (aligned_cell w.represents w.cap a z)
  have p : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
  filter_upwards [patch_ae mk w.regional.cells T,ae_restrict_of_ae e,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae p] with t l eq h i
  have j : t ∈ Ioo 0 T := ⟨h.1,lt_of_le_of_ne h.2 i⟩
  have v n (d : t ∈ Ioo 0 (τ (z n))) :
      ∀ᵐ y : Space, y+a (z n) ∉ closedBall 0 (R (z n)+t) →
        atPoint (f (z n) t) (y+a (z n)) = 0 :=
    (measurePreserving_add_right volume (a (z n))).quasiMeasurePreserving.ae
      (fiber_zero ((r (z n)).location t (Ioo_subset_Icc_self d)).1)
  filter_upwards [l,ae_all_iff.mpr eq,ae_all_iff.mpr fun n => ae_all_iff.mpr (v n)]
    with y g e₀ q off
  apply cell_zero (g j)
  filter_upwards [eventually_inside w.reach w.mono j,off] with n d u
  exact (e₀ n d).trans (q n d u)

theorem spatial_fixed {R : ℝ} (w : Sample τ f T L C (fun _ => 0) s P' F z g)
    (r : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) R (x n) (Y n) (u n) (f n)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y : Space,
      y ∉ closedBall 0 (R+T) → cellsOf L g (WithLp.toLp 2 (t,y)) = 0 := by
  filter_upwards [w.spatial (R := fun _ => R) r,ae_restrict_mem measurableSet_Ioc] with t q h
  filter_upwards [q] with y i j
  apply i
  exact .of_forall fun _ d => j (closedBall_subset_closedBall
    (show R+t ≤ R+T by gcongr; exact h.2) (by simpa using d))

theorem escaping {Λ : ℕ → ℝ} {R : ℝ} (w : Sample τ f T L C a s P' F z g)
    (r : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (Λ n*R)
      (x n) (Y n) (u n) (f n))
    (growth : Tendsto Λ atTop atTop)
    (far : Tendsto (fun n => ‖PlanarCap.reference Λ a (z n)‖) atTop atTop) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y : Space,
      cellsOf L g (WithLp.toLp 2 (t,y)) = 0 := by
  filter_upwards [w.spatial (R := fun n => Λ n*R) r] with t q
  filter_upwards [q] with y i
  apply i
  filter_upwards [(growth.comp w.mono.tendsto_atTop).eventually (eventually_ge_atTop 1),
    far.eventually (eventually_gt_atTop (R + |t| + ‖y‖))] with n h e
  change 1 ≤ Λ (z n) at h
  have p : 0 < Λ (z n) := zero_lt_one.trans_le h
  change R + |t| + ‖y‖ < ‖(Λ (z n))⁻¹ • a (z n)‖ at e
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,lt_inv_mul_iff₀ p] at e
  rw [mem_closedBall,dist_zero_right]
  have j := norm_le_norm_sub_add (a (z n)) (-y)
  rw [sub_neg_eq_add,norm_neg,add_comm _ y] at j
  nlinarith [le_abs_self t,mul_le_mul_of_nonneg_right h (abs_nonneg t),
    mul_le_mul_of_nonneg_right h (norm_nonneg y)]

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
