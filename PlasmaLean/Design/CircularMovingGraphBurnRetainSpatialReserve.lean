/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialMargin

/-! # Prefix reserves and nuclear yield for the retained-helium transfer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain

open MeasureTheory Set Fields Filter
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch PlasmaLean.Contract
open Operating hiding Layer I species history region limits performance local_profile transport
  SpatialErrors SpatialLedger spatial_transfer spatial_family
open scoped NNReal

variable {a b : Reference} {g : Geometry} {h : PulseHistory 10} {ρ : ℝ}

/-- A uniform upper power error costs elapsed time times that error on every prefix. -/
theorem prefix_error {p q : PulseRate 10} {d t : ℝ} (e : ∀ s ∈ I, p.rate s ≤ q.rate s + d)
    (ht : t ∈ I) : p.total t ≤ q.total t + t*d := by
  have m := p.total_mono (pair 1 1 q (.const 10 d)) (by
    intro s hs
    change _ ≤ 1*q.rate s + 1*d
    simpa only [one_mul] using e s hs) ht
  rwa [pair_total _ _ _ _ ht,PulseRate.total_const,one_mul,one_mul] at m

/-- Sum the two stock estimates with the occupied volumes, including their distinct
electron densities. No pointwise bound on the energy per transfer is required. -/
theorem occupied_reserve (a b : Reference)
    (hc : ρ ∈ Ioc (0:ℝ) 1) {t} (ht : t ∈ I) :
    0.00074*Fusion.keV*g.count ρ*t ≤
      3500/17589*(power g ρ a.release b.release).total t - (power g ρ a.dep b.dep).total t := by
  obtain ⟨c,s⟩ := g.weights hc
  rw [power,power,pair_total _ _ _ _ ht,pair_total _ _ _ _ ht,Geometry.count]
  linarith only [mul_le_mul_of_nonneg_left (a.available ht) (mul_nonneg joule.le c.1),
    mul_le_mul_of_nonneg_left (b.available ht) (mul_nonneg joule.le s.1)]

/-- Every prefix of the actual pulse has enough released alpha energy.
The remaining reserve is strictly positive for positive elapsed time. -/
theorem SpatialErrors.reserve (e : SpatialErrors g a b ρ h) {t} (ht : t ∈ I) :
    0.00004*Fusion.keV*g.count ρ*t ≤ Fusion.alphaEnergy/Fusion.fusionEnergy*h.fusion.total t -
      (h.volume 1).alphaDep.total t := by
  have ra : Fusion.alphaEnergy / Fusion.fusionEnergy = (3500:ℝ)/17589 := by
    norm_num [Fusion.alphaEnergy,Fusion.fusionEnergy,Fusion.keV]
  rw [ra]
  have f := prefix_error (p := (power g ρ a.release b.release)) (q := h.fusion)
    (fun s hs => sub_le_iff_le_add.mp (e.birth s hs)) ht
  have d := prefix_error e.dep ht
  have pos := mul_nonneg (mul_nonneg joule.le (design_count_pos g e.cut).le) ht.1
  linarith only [f,d,occupied_reserve (g := g) a b e.cut ht,pos]

/-- The residual gain margin accounts for the ten-second integrated fusion error. -/
theorem SpatialErrors.yield (e : SpatialErrors g a b ρ h) :
    816.98*Fusion.keV*g.count ρ ≤ h.fusion.total 10 := by
  obtain ⟨c,s⟩ := g.weights e.cut
  have ht : (10:ℝ) ∈ I := right_mem_Icc.mpr (by norm_num)
  have f := prefix_error (p := (power g ρ a.release b.release)) (q := h.fusion)
    (fun u hu => sub_le_iff_le_add.mp (e.birth u hu)) ht
  change (power g ρ a.release b.release).total 10 ≤ _ at f
  rw [power,pair_total _ _ _ _ ht,Geometry.count] at f
  rw [Geometry.count]
  linarith only [f,mul_le_mul_of_nonneg_left a.output (mul_nonneg joule.le c.1),
    mul_le_mul_of_nonneg_left b.output (mul_nonneg joule.le s.1)]

/-- Zero release cannot pass the integrated yield test. -/
theorem SpatialErrors.release_pos (e : SpatialErrors g a b ρ h) : 0 < h.fusion.total 10 :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) joule) (design_count_pos g e.cut)) e.yield

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
