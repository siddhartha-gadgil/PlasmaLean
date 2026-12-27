/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapGlobal

/-! # Particle inventories on the occupied phase cylinder -/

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

theorem global_moments {R : ℝ} (w : Sample τ f T L C (fun _ => 0) s P' F z g)
    (r : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) R (x n) (Y n) (u n) (f n)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : Weight, (∀ i, Continuous (φ i)) →
      Tendsto (fun n => moment φ t (f (z n) t)) atTop (𝓝 (phaseMoment L g φ t)) := by
  let X := closedBall (0:Space) (R+T)
  let D₀ := Icc (0:ℝ) T ×ˢ (X ×ˢ closedBall (0:Space) L)
  have compact : IsCompact D₀ := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨χ,one,kχ,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen compact
    isOpen_univ (subset_univ D₀)
  have mk : MeasurableSet (slab T) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have b : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
  filter_upwards [w.phase_trace,w.spatial_fixed (R := R) r,patch_ae mk w.regional.cells T,
    ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae b] with t h off cell ht nt
  intro φ c
  let ψ : Weight := fun i y => χ y * φ i y
  have test : Test ψ := ⟨fun i => χ.continuous.mul (c i),fun _ =>
    (show HasCompactSupport (⇑χ) from kχ).mul_right⟩
  have l : t ∈ Ioo 0 T := ⟨ht.1,lt_of_le_of_ne ht.2 nt⟩
  have good (i : Fin 6) (x y : Space) (hx : x ∈ X) (hy : y ∈ closedBall 0 L) :
      ψ i (t,x,y) = φ i (t,x,y) := by
    have e : χ (t,x,y) = 1 := one (show (t,x,y) ∈ D₀ from ⟨Ioc_subset_Icc_self ht,hx,hy⟩)
    exact congrArg (· * _) e |>.trans (one_mul _)
  have eq : phaseMoment L g ψ t = phaseMoment L g φ t := by
    apply integral_congr_ae
    filter_upwards [off,cell] with y o a
    apply integral_congr_ae
    filter_upwards [(a l).limit.support,Lp.coeFn_zero ℝ 1 Species.μ] with v d e
    change cellsOf L g (WithLp.toLp 2 (t,y)) v * ψ v.1 (t,y,v.2) =
      cellsOf L g (WithLp.toLp 2 (t,y)) v * φ v.1 (t,y,v.2)
    by_cases hy : y ∈ X
    · by_cases hv : v.2 ∈ closedBall (0:Space) L
      · rw [good _ _ _ hy hv]
      · rw [d hv,zero_mul,zero_mul]
    · rw [o hy,e,Pi.zero_apply,zero_mul,zero_mul]
  rw [← eq]
  refine (h ψ test).congr' ?_
  filter_upwards [eventually_inside w.reach w.mono l] with n j
  apply integral_congr_ae
  filter_upwards [((r (z n)).location t (Ioo_subset_Icc_self j)).1,
    w.cap (z n) t (Ioo_subset_Icc_self j)] with y a b
  simp only [eval,offsetTest,sub_zero]
  by_cases hx : y.1 ∈ closedBall 0 (R+t)
  · by_cases hv : y.2.2 ∈ closedBall (0:Space) L
    · rw [good _ _ _ (closedBall_subset_closedBall (add_le_add_right ht.2 R) hx) hv]
    · rw [b hv,zero_mul,zero_mul]
  · rw [a hx,zero_mul,zero_mul]

end Sample
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
