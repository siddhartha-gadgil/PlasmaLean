/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialTransfer

/-! # Large-device transfer from uniform errors and the occupied power estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain

open MeasureTheory Set Fields Filter
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch PlasmaLean.Contract
open Operating hiding Layer I species history region limits performance local_profile transport
  SpatialErrors SpatialLedger spatial_transfer spatial_family
open scoped NNReal

variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {a : Layer T hT 0.01}
    {b : Layer T hT 0.009} {g : Geometry} {h : PulseHistory 10} {ρ : ℝ}

open scoped Topology

/-- A uniform one-sided comparison using one scale ε for all design errors
and a common power tolerance P in watts for the two occupied rates. The density
unit is the core launch density. The cut bounds allow arbitrarily small cuts. -/
structure UniformErrors (g : Geometry) (a : Layer T hT 0.01) (b : Layer T hT 0.009)
    (ρ : ℝ) (h : PulseHistory 10) (ε P : ℝ) : Prop where
  occupied : ρ ∈ Ioc g.θ 1
  heat : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, (region g a b r).energy t -
    ε*Fusion.keV*g.count r ≤ (h.volume r).energy t
  particles : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, (species g a b r i).inventory t -
    ε*g.count r ≤ ((h.volume r).species i).inventory t
  density : ∀ r ∈ Icc (0:ℝ) (g.θ/2), ∀ t ∈ I, ∀ i, (species g a b r i).density t -
    ε*10^20 ≤ ((h.volume r).species i).density t
  core : ∀ r ∈ Icc (0:ℝ) (g.θ/2), ∀ t ∈ I, ∀ i, (species g a b r i).temperature t -
    ε ≤ ((h.volume r).species i).temperature t
  edge : ∀ t ∈ I, ∀ i, ((h.volume 1).species i).temperature t ≤
    (species g a b 1 i).temperature t + ε
  birth : ∀ t ∈ I, (region g a b ρ).fusion.rate t - P ≤ h.fusion.rate t
  dep : ∀ t ∈ I, (h.volume 1).alphaDep.rate t ≤ (region g a b ρ).alphaDep.rate t + P

/-- Explicit simultaneous tolerances sufficient for the comparison theorem. -/
theorem UniformErrors.sufficient {ε P} (u : UniformErrors g a b ρ h ε P) (d : ε ≤ 0.002)
    (w : P ≤ 0.0003*Fusion.keV*g.count ρ) : SpatialErrors g a b ρ h := by
  refine ⟨u.occupied,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr t ht
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [d] : ε ≤ 0.9) joule.le)
      (design_count_pos g hr).le) _).trans (u.heat r hr t ht)
  · intro r hr t ht i
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right d (design_count_pos g hr).le) _).trans
      (u.particles r hr t ht i)
  · intro r hr t ht i
    exact (sub_le_sub_left (by linarith only [d] : ε*10^20 ≤ 5*10^18) _).trans
      (u.density r hr t ht i)
  · intro r hr t ht i
    exact (sub_le_sub_left (by linarith only [d] : ε ≤ 0.25) _).trans (u.core r hr t ht i)
  · intro t ht i
    exact (u.edge t ht i).trans (add_le_add le_rfl (by linarith only [d]))
  · intro t ht
    have cut : ρ ∈ Ioc (0:ℝ) 1 := ⟨g.inner.trans u.occupied.1,u.occupied.2⟩
    have m := mul_pos joule (design_count_pos g cut)
    exact (sub_le_sub_left (by linarith only [w,m] : P ≤ 0.002*Fusion.keV*g.count ρ) _).trans
      (u.birth t ht)
  · exact fun t ht => (u.dep t ht).trans (add_le_add le_rfl w)

/-- Scale separation for the occupied power estimate. The left side is the absolute
error bound at scale L. The right side is a fixed allowance per occupied electron. -/
theorem power_tolerance {C c L n : ℝ} (hc : 0 < c) (hl : 0 < L) (v : c*L^3 ≤ n)
    (size : C/(0.0003*Fusion.keV*c) ≤ Real.sqrt L) :
    C*L^2*Real.sqrt L ≤ 0.0003*Fusion.keV*n := by
  have j := joule
  have k := (div_le_iff₀ (by positivity : 0 < 0.0003*Fusion.keV*c)).mp size
  calc
    _ ≤ Real.sqrt L * (0.0003*Fusion.keV*c) * L^2 * Real.sqrt L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (sq_nonneg L))
        (Real.sqrt_nonneg L)
    _ = 0.0003*Fusion.keV*c * L^2 * (Real.sqrt L)^2 := by ring
    _ = 0.0003*Fusion.keV*(c*L^3) := by rw [Real.sq_sqrt hl.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)

/-- Large-device transfer in the scaling of N-469. The two absolute power discrepancies
are of order L to the five halves on the occupied reference. The normalized errors on
design cuts and diagnostics tend uniformly to zero, allowing a slower collar contribution.
This theorem takes those estimates as premises and does not produce a kinetic solution. -/
theorem spatial_family_scaled {ι : Type*} {f : Filter ι} (G : ι → Geometry) (R : ι → ℝ)
    (H : ι → PulseHistory 10) {L ε : ι → ℝ} {C c : ℝ} (hc : 0 < c)
    (large : Tendsto L f atTop) (small : Tendsto ε f (𝓝 0))
    (volume : ∀ᶠ i in f, c*(L i)^3 ≤ (G i).count (R i))
    (ledger : ∀ᶠ i in f, SpatialLedger (G i) (R i) (H i))
    (err : ∀ᶠ i in f, UniformErrors (G i) a b (R i) (H i) (ε i)
      (C*(L i)^2*Real.sqrt (L i))) :
    ∀ᶠ i in f, FinitePulsePerformance (spatialTarget (G i)) (H i) := by
  apply spatial_family (a := a) (b := b) G R H ledger
  have size := (Real.tendsto_sqrt_atTop.comp large).eventually
    (eventually_ge_atTop (C/(0.0003*Fusion.keV*c)))
  filter_upwards [volume,err,large.eventually (eventually_gt_atTop 0),size,
    small.eventually_lt_const (by norm_num : (0:ℝ) < 0.002)] with i v u hi z d
  exact u.sufficient d.le (power_tolerance hc hi v z)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
