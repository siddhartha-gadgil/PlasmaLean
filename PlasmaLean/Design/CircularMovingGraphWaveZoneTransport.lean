/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneBall

/-! # Causality of volume-preserving flights and angular jumps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {P : Type} [MeasurableSpace P] {μ : Measure P}

/-- The inverse trajectory of a flight, over the chosen time interval.
All momentum coordinates may change, including a discrete species label. -/
def Travels (L : PhaseL2 μ →ₗᵢ[ℝ] PhaseL2 μ) (d : ℝ) : Prop :=
  ∃ Y : Space × P → Space × P,
    (∀ u : PhaseL2 μ, ⇑(L u) =ᵐ[volume.prod μ] u ∘ Y) ∧
    (∀ᵐ z ∂volume.prod μ, dist (Y z).1 z.1 ≤ d) ∧
    MeasurePreserving Y (volume.prod μ) (volume.prod μ)

variable {L : PhaseL2 μ →ₗᵢ[ℝ] PhaseL2 μ} {δ : ℝ}

theorem Travels.shrink (q : Travels L δ) (u : PhaseL2 μ) (a : Space) (r : ℝ) :
    ‖restrictBall a r (L u)‖ ≤ ‖restrictBall a (r+δ) u‖ := by
  obtain ⟨Y,e,v,m⟩ := q
  refine le_trans ?_ (L.norm_map (restrictBall a (r+δ) u)).le
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [e u,e (restrictBall a (r+δ) u),v,ball_ae a r (L u),
    m.quasiMeasurePreserving.ae (ball_ae a (r+δ) u)] with z h g l b d
  change ‖insideBall a r (L u) z‖ ≤ _
  rw [b,g,Function.comp_apply]
  by_cases k : z ∈ cylinder a r P
  · have b : Y z ∈ cylinder a (r+δ) P := by
      refine ⟨mem_ball.mpr ?_,mem_univ _⟩
      rw [add_comm]
      exact (dist_triangle _ z.1 _).trans_lt (add_lt_add_of_le_of_lt l (mem_ball.mp k.1))
    rw [indicator_of_mem k,h,Function.comp_apply]
    rw [indicator_of_mem b] at d
    exact le_of_eq (congrArg norm d.symm)
  rw [indicator_of_notMem k,norm_zero]
  exact norm_nonneg _

variable {U : ℝ → ℝ → PhaseL2 μ →ₗᵢ[ℝ] PhaseL2 μ}

theorem causal (q : ∀ s t, s ≤ t → Travels (U s t) (t-s)) (a : Space) :
    Causal (restrictBall a) U := by
  refine ⟨cut_joint _,?_⟩
  intro r s t l u
  simpa only [show r-t+(t-s) = r-s by ring] using (q s t l).shrink u a (r-t)

variable {ι : Type} [Fintype ι]

def scatter (w : ι → ℝ) (Q : ι → PhaseL2 μ →ₗᵢ[ℝ] PhaseL2 μ) (f : PhaseL2 μ) :=
  ∑ i, w i • Q i f

theorem scatter_contract {w : ι → ℝ} (p : ∀ i, 0 ≤ w i) (n : ∑ i, w i = 1)
    {Q : ι → PhaseL2 μ →ₗᵢ[ℝ] PhaseL2 μ} (q : ∀ i, Travels (Q i) 0)
    (f : PhaseL2 μ) (a : Space) (r : ℝ) :
    ‖restrictBall a r (scatter w Q f)‖ ≤ ‖restrictBall a r f‖ := by
  rw [scatter,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * ‖restrictBall a r f‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,Real.norm_of_nonneg (p i)]
      apply mul_le_mul_of_nonneg_left _ (p i)
      simpa only [add_zero] using (q i).shrink f a r
    _ = _ := by rw [← Finset.sum_mul,n,one_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
