/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunch

/-! # Protected physical core and magnetic transform through the pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}
open LaunchSI

open PlasmaLean.Design.ShapedWallSheet

/-- Scale the whole quiet region, including its propagation margin.
Using a fixed unscaled margin at the longer clock would be insufficient. -/
def diluteCore (d : Device τ b) (a Λ : ℝ) : Set Space :=
  Dilation.back (a^2) ⁻¹' quietCore d.v (SI.light*Λ)

def DiluteClear (d : Device τ b) (a Λ : ℝ) : Prop :=
  let D := size a Λ
  range (torusMap (D • d.pair.R) (D • d.pair.z)) ⊆ d.diluteCore a Λ ∧
  range (torusMap (D • d.pair.S) (D • d.pair.w)) ⊆ d.diluteCore a Λ ∧
  closure ((fun x => D • x) '' core d.pair.S d.pair.w) ⊆ d.diluteCore a Λ

theorem dilute_clear (ha : 0 < a) (u : d.pair.Clear (SI.light*Λ)) : d.DiluteClear a Λ := by
  have q := (pow_pos ha 2).ne'
  have f {A : Set Space} (e : (fun x => (SI.light*Λ) • x) '' A ⊆ quietCore d.v (SI.light*Λ)) :
      (fun x => size a Λ • x) '' A ⊆ d.diluteCore a Λ := by
    rintro _ ⟨x,hx,rfl⟩
    apply e
    exact ⟨x,hx,by dsimp only; rw [Dilation.back,size,← smul_smul (a^2),inv_smul_smul₀ q]⟩
  obtain ⟨i,o,b⟩ := u
  rw [range_dilate] at i o
  unfold DiluteClear
  dsimp only
  rw [range_dilate,range_dilate]
  refine ⟨f i,f o,?_⟩
  have m : MapsTo (Dilation.back (a^2))
      ((fun x => size a Λ • x) '' core d.pair.S d.pair.w)
      ((fun x => (SI.light*Λ) • x) '' core d.pair.S d.pair.w) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,by dsimp only; rw [Dilation.back,size,← smul_smul (a^2),inv_smul_smul₀ q]⟩
  exact fun _ h => b (m.closure (by unfold Dilation.back; fun_prop) h)

theorem dilute_open (d : Device τ b) (a : ℝ) (pl : 0 < Λ) : IsOpen (d.diluteCore a Λ) :=
  (quiet_open d.v (mul_pos light_pos pl)).preimage
    (show Continuous (Dilation.back (a^2)) by unfold Dilation.back; fun_prop)

theorem dilute_time {t : ℝ} (ha : 0 < a) (ht : t ∈ Icc 0 (a^2*10)) :
    t/a^2 ∈ Icc (0:ℝ) 10 :=
  ⟨div_nonneg ht.1 (sq_nonneg _),(div_le_iff₀ (pow_pos ha 2)).mpr (by rw [mul_comm]; exact ht.2)⟩

variable {tol : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol}

theorem quiet_fields (ha : 0 < a) (u : r.Undisturbed)
    {t : ℝ} (ht : t ∈ Icc 0 (a^2*10)) :
    EqOn (DiluteMaxwell.electric a r t) 0 (d.diluteCore a Λ) ∧
    EqOn (DiluteMaxwell.magnetic a r t) (d.launchField a Λ) (d.diluteCore a Λ) := by
  constructor
  · intro z hz
    rw [DiluteMaxwell.electric,DiluteMaxwell.rescale,
      (u.2 _ (dilute_time ha ht) ((a^2)⁻¹ • z) hz.2).1,smul_zero]
    rfl
  intro z hz
  rw [DiluteMaxwell.magnetic,DiluteMaxwell.rescale,(u.2 _ (dilute_time ha ht) ((a^2)⁻¹ • z) hz.2).2,
    smul_smul,strength_eq ha]
  rw [back_eq]
  rfl

theorem quiet_transform (ha : 0 < a) (pl : 0 < Λ) (u : r.Undisturbed)
    (q : d.DiluteClear a Λ) {t : ℝ} (ht : t ∈ Icc 0 (a^2*10)) (φ ψ : ℝ) :
    let D := size a Λ
    EmbeddedCurrentFreeTransform (permeability Gyro.epsVac) (DiluteMaxwell.magnetic a r t)
      {⟨D • d.pair.R,D • d.pair.z,d.u₁.ι,φ⟩,⟨D • d.pair.S,D • d.pair.w,d.u₂.ι,ψ⟩} 0 (1/3) := by
  have p : 0 < permeability Gyro.epsVac := by
    rw [← magnetic_match Gyro.eps_pos]
    exact mul_pos (pow_pos (magnetic_positive Gyro.eps_pos) 2) pulsePermeability_pos
  have k := embeddedCurrentFreeTransform_smul_zero (strength_pos ha)
    (dilate_transform (d.pair.current _ φ ψ p) (size_pos ha pl))
  apply transform_local k
  intro b hb z
  apply (quiet_fields ha u ht).2.symm.eventuallyEq_of_mem
  apply (d.dilute_open a pl).mem_nhds
  rcases hb with rfl|hb
  · exact q.1 (mem_range_self z)
  have h : b = ⟨size a Λ • d.pair.S,size a Λ • d.pair.w,d.u₂.ι,ψ⟩ := hb
  subst b
  exact q.2.1 (mem_range_self z)

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
