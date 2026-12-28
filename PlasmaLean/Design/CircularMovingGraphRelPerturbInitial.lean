/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbCounts

/-! # Launch comparison through number, velocity, energy and stress moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open Kernel.Local.Reaction PlanarCap Transfer Pulse Column
open Bath.Burn Bath.Burn.Retain Cuts
open scoped RealInnerProductSpace

/-- Equality of the readings on two cells. The first cell is observed,
the second is the radial reference. All six species are compared. -/
structure Same (u v : Cell) : Prop where
  count : ∀ i : Fin 6, rawCount u i = rawCount v i
  kinetic : ∀ i : Fin 6, (∫ p, u (i,p) * shellK (masses i) p) =
    ∫ p, v (i,p) * shellK (masses i) p
  thermal : ∀ i : Fin 6, (∫ p, u (i,p) *
    (masses i * ‖Rel.Profile.speedVector (masses i) p‖^2 / 2)) =
    ∫ p, v (i,p) * (masses i * ‖Rel.Profile.speedVector (masses i) p‖^2 / 2)
  momentum : ∀ (i : Fin 6) (X : Space), (∫ p, u (i,p) * ⟪X,p⟫) =
    ∫ p, v (i,p) * ⟪X,p⟫
  current : ∀ (i : Fin 6) (X : Space),
    (∫ p, u (i,p) * ⟪X,Rel.Profile.speedVector (masses i) p⟫) =
    ∫ p, v (i,p) * ⟪X,Rel.Profile.speedVector (masses i) p⟫
  stress : ∀ (i : Fin 6) (X Y : Space), (∫ p, u (i,p) * Kernel.stressTest (masses i) X Y p) =
    ∫ p, v (i,p) * Kernel.stressTest (masses i) X Y p

theorem Same.refl (u : Cell) : Same u u :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Moments.same {f g : Phase → ℝ} {x : Space} {u v : Cell}
    (m : Moments f g) (hu : ⇑u =ᵐ[Species.μ] fun y => g (x,y))
    (hv : ⇑v =ᵐ[Species.μ] fun y => f (x,y)) : Same u v := by
  have eq (i : Fin 6) {W : Space → ℝ} (h : Identical f g x i W) :
      (∫ p, u (i,p) * W p) = ∫ p, v (i,p) * W p := by
    refine Eq.trans (integral_congr_ae ?_) (Eq.trans h (integral_congr_ae ?_))
    · filter_upwards [species_ae hu i] with p hp
      rw [hp]
    filter_upwards [species_ae hv i] with p hp
    rw [hp]
  refine ⟨?_,fun i => eq i (m.kinetic x i),fun i => eq i (m.thermal x i),
    fun i A => eq i (m.momentum x i A),fun i A => eq i (m.current x i A),
    fun i A B => eq i (m.stress x i A B)⟩
  intro i
  exact (integral_congr_ae (species_ae hu i)).trans
    ((m.total x i).trans (integral_congr_ae (species_ae hv i)).symm)

variable {D I O W : Set Space} {δ Λ : ℝ} {α : Kernel.Preparation} {κ : ℝ}
    {X : Kernel.Zone α κ 1} {Y : Kernel.Zone α κ 0.9}
    {w : Total} {u : ℝ → Space → Cell} {s : SI.System W}
    {r : Calibrated} {P : Parameters} (a : Profile D δ)

/-- The two populated regions permit angular changes preserving all
specified moments. The initial exterior is still empty. -/
def InitialPiece (u : Cell) (X : Kernel.Zone α κ 1) (Y : Kernel.Zone α κ 0.9)
    (I O : Set Space) (x : Space) :=
  SI.System.Split I O (Same u ((inventory X).cell 0))
    (Same u ((inventory Y).cell 0)) (u = 0) x

theorem Profile.initial_piece (d : δ ≤ 1) (h : Agrees X Y I O 1 Λ w)
    (init : ∀ᵐ z, u 0 z = atPoint (a.modulate d w) z) :
    ∀ᵐ z, InitialPiece (u 0 z) X Y (Dilation.back Λ ⁻¹' I) (Dilation.back Λ ⁻¹' O) z := by
  filter_upwards [init,RelFiber.curry_ae ENNReal.one_ne_top (a.modulate d w),
    Measure.ae_ae_of_ae_prod (a.rep d h),Measure.ae_ae_of_ae_prod (datum_ae h),
    Measure.ae_ae_of_ae_prod h,Measure.ae_ae_of_ae_prod (a.near d w).vacant]
    with z e j k m n v
  rw [e]
  have same (c : Cell) := (a.moments X Y (Dilation.back Λ ⁻¹' I) (Dilation.back Λ ⁻¹' O)).same
    (x:=z) (v:=c) (u:=atPoint (a.modulate d w) z) (EventuallyEq.trans j k)
  refine ⟨fun i => ?_,fun o i => ?_,fun o => ?_⟩
  · apply same
    refine (((inventory X).cell_ae 0).trans ?_).trans m
    filter_upwards [n] with y hy
    exact (Discrepancy.Exterior.start_value (inventory X) y).symm.trans (hy.1 i).symm
  · apply same
    refine (((inventory Y).cell_ae 0).trans ?_).trans m
    filter_upwards [n] with y hy
    rw [hy.2.1 ⟨o,i⟩,one_mul]
    exact (Discrepancy.Exterior.start_value (inventory Y) y).symm
  apply Lp.ext
  refine EventuallyEq.trans j (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  filter_upwards [n,v] with y hy vy
  exact vy (hy.2.2 o)

theorem inventory_share {N : ℝ} (Z : Kernel.Zone α κ N) (i : Contract.PulseSpecies) :
    rawCount ((inventory Z).cell 0) (position i).castSucc.castSucc = N * launchShare i := by
  refine Eq.trans (integral_congr_ae ?_) (packet_share Z i)
  filter_upwards [species_ae ((inventory Z).cell_ae 0) (position i).castSucc.castSucc]
    with p h
  exact h.trans (Discrepancy.Exterior.start_value (inventory Z) _).symm

/-- The simultaneous SI thermal slots have the prescribed launch counts
on every observation set, including the perturbed collar. -/
theorem launch (th : Spatial.Thermal s r P u)
    (eq : ∀ᵐ x, InitialPiece (Operation.restore u 0 x) X Y I O x)
    (E : Set Space) : s.Launch I O E := by
  intro i
  filter_upwards [ae_restrict_of_ae eq] with x h
  rw [Operation.number th]
  change 10^20 * rawCount (Operation.restore u 0 x) (position i).castSucc.castSucc = _
  refine SI.System.Split.eq h (fun k => ?_) (fun k => ?_) (fun k => ?_)
  · rw [k.count,inventory_share]
    ring
  · rw [k.count,inventory_share]
    ring
  rw [k,rawCount,integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ)
    (position i).castSucc.castSucc),mul_zero]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
