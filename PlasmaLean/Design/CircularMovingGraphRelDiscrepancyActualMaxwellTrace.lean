/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellSolution
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonInput

/-! # Selection of physical traces on a common time interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {t T C e L R r : ℝ} {g : SpaceSlots} {D : Set Space} {b h₀ : Space}
    {Y : Space → MaxwellGroup.Fiber} {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}
    {U : Spacetime → Values}

theorem trace_evolution {E B J : Spacetime → Space} {A F G : Space → Space}
    (p : 0 ≤ t) (a : Evolution t D E B J A F)
    (b : ∀ᵐ x, x ∈ D → F x = G x) : Evolution t D E B J A G := by
  intro φ k e
  have m : face G e φ t = face F e φ t := by
    apply integral_congr_ae
    filter_upwards [b] with x h
    by_cases i : x ∈ D
    · rw [h i]
    rw [image_eq_zero_of_notMem_tsupport (k.support t (right_mem_Icc.mpr p) x i),
      zero_mul,zero_mul]
  rw [m]
  exact a φ k e

theorem traces (p : 0 ≤ t) (d : IsCompact D)
    (s : Maxwell.Solution t R D masses (charges e) (slots (cropped L g))
      (Transport.electric ∘ U) (Transport.magnetic ∘ U) 0 (firstB Y h₀)
      (lastE V J t) (lastB V J h₀ t))
    (b : ∀ᵐ x, x ∈ D → U (WithLp.toLp 2 (t,x)) =
      Transport.pair (forced V (fun y => -J y) t) (fun _ => h₀) x) :
    Maxwell.Solution t R D masses (charges e) (slots (cropped L g))
      (Transport.electric ∘ U) (Transport.magnetic ∘ U) 0 (firstB Y h₀)
      (Common.electricAt U t) (Common.magneticAt U t) := by
  have f : ∀ᵐ x, x ∈ D → lastE V J t x = Common.electricAt U t x := by
    filter_upwards [b] with x h hx
    rw [Common.electricAt,h hx]
    rfl
  have j : ∀ᵐ x, x ∈ D → lastB V J h₀ t x = Common.magneticAt U t x := by
    filter_upwards [b] with x h hx
    rw [Common.magneticAt,h hx]
    rfl
  have a := s.fields
  exact ⟨s.finite,⟨a.ele,a.mag,a.initE,a.initB,
    a.lastE.congr ((ae_restrict_iff' d.measurableSet).mpr f),
    a.lastB.congr ((ae_restrict_iff' d.measurableSet).mpr j)⟩,
    ⟨trace_evolution p s.laws.ampere f,trace_evolution p s.laws.faraday j,
      s.laws.charge,s.laws.magnetic⟩⟩

theorem equations_of_conserved (a : ∀ i, LimitBox C (g i))
    (n : ∀ᵐ x, readE (Y x) = 0) (q : ∀ D, IsCompact D → Solenoidal D (firstB Y h₀))
    (c : ∀ {b : Space} {r : ℝ} {U : Spacetime → Values} {D : Set Space} {R t : ℝ},
      IsCompact D → D ⊆ ball b r → L ≤ R → Integrable U (tube t D) →
      Lab.FieldOn T L e g Y (fun _ => h₀) b r U → t ∈ Ioo 0 T → Charge t R e L D g) :
    Common.Equations T L e g Y (fun _ => h₀) := by
  intro b r U D R d z en _ i o
  obtain ⟨V,J,u,l⟩ := o
  have o' : Lab.FieldOn T L e g Y (fun _ => h₀) b r U := ⟨V,J,u,l⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [l,ae_restrict_mem measurableSet_Ioo] with t h ht
  have m : Integrable U (tube t D) := i.mono_set
    (fun _ x => ⟨Ioo_subset_Ioo_right ht.2.le x.1,z x.2⟩)
  have s := solution (Ioo_subset_Icc_self ht) d z u o' m a en
    (n.mono fun _ hx _ => hx) (q D d) (c d z en m o' ht)
  exact traces ht.1.le d s (((ae_restrict_iff' measurableSet_ball).mp h).mono
    fun _ hx i => hx (z i))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
