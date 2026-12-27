/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneTransport
public import PlasmaLean.Design.CircularMovingGraphRelFlightLp
public import PlasmaLean.Design.CircularMovingGraphRelFlightBounds

/-! # The local estimate for a relativistic Lorentz flight in prescribed fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


open Bath.Burn.Rel.Flight

variable {m : ℝ} (q : ℝ) (E B : Bath.Burn.Rel.Flight.Field) (hm : 0 < m)

abbrev SpacePhase := PhaseL2 (volume : Measure Space)

def motion (s t : ℝ) : SpacePhase →ₗᵢ[ℝ] SpacePhase :=
  (lorentz q E B hm).transportLp (volume.prod volume) 2 s t

theorem motion_travels (s t : ℝ) (h : s ≤ t) :
    Travels (motion q E B hm s t) (t-s) := by
  let d := lorentz q E B hm
  refine ⟨d.run t s,d.transportLp_ae _ 2 s t,?_,d.preserves _ t s⟩
  filter_upwards with x
  rw [dist_eq_norm]
  simpa only [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using light q E B hm t s x

theorem motion_causal (a : Space) : Causal (restrictBall a) (motion q E B hm) :=
  causal (motion_travels q E B hm) a

theorem motion_continuous :
    Continuous (fun z : ℝ × ℝ × SpacePhase => motion q E B hm z.1 z.2.1 z.2.2) :=
  (lorentz q E B hm).transportLp_continuous _ _ (by norm_num)

/-- There is no dependence on the rotation frequency or the field norm
in this bound. The source S includes the residual about the reference. -/
theorem motion_estimate {ι : Type} [Fintype ι] {w : ι → ℝ} (p : ∀ i, 0 ≤ w i)
    (n : ∑ i, w i = 1) {Q : ι → SpacePhase →ₗᵢ[ℝ] SpacePhase} (j : ∀ i, Travels (Q i) 0)
    {f S : ℝ → SpacePhase} {T ρ t : ℝ}
    (b : Mild T ρ (motion q E B hm) f (fun t => scatter w Q (f t)) S)
    (ht : t ∈ Icc 0 T) (a : Space) (r : ℝ) :
    distance (restrictBall a) f r t ≤ ‖restrictBall a r (f 0)‖ +
      ∫ s in (0:ℝ)..t, distance (restrictBall a) S r s :=
  b.control (fun s _ => scatter_contract p n j (f s) a _) (motion_causal q E B hm a) ht

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
