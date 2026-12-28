/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellData

/-! # Identification of the signed representatives on both time faces -/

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

private theorem values_add (v u : MaxwellGroup.State) (h : ∀ᵐ x, x ∈ D → u x = MaxwellGroup.magnetic h₀) :
    ∀ᵐ x, x ∈ D → readE ((v+u) x) = readE (v x) ∧ readB ((v+u) x) = readB (v x) + h₀ := by
  filter_upwards [h,Lp.coeFn_add v u] with x hx hv i
  rw [hv,Pi.add_apply,hx i,map_add,map_add,RelBackground.read_magnetic,
    RelBackground.read_electric,add_zero]
  exact ⟨rfl,rfl⟩

private theorem residual (v w : MaxwellGroup.State) (z : ∀ᵐ x, x ∈ D → w x = 0) :
    ∀ᵐ x, x ∈ D → (-v + -w) x = -v x := by
  filter_upwards [z,Lp.coeFn_add (-v) (-w),Lp.coeFn_neg v,Lp.coeFn_neg w] with x i e f k hx
  rw [e,Pi.add_apply,f,k,Pi.neg_apply,Pi.neg_apply,i hx,neg_zero,add_zero]

theorem represents (ht : t ∈ Icc 0 T) (k : IsCompact D) (z : D ⊆ ball b r)
    (a : FieldData masses (charges e) T L g Y b r V J)
    (o : Lab.FieldOn T L e g Y (fun _ => h₀) b r U) (n : ∀ᵐ x, x ∈ D → readE (Y x) = 0)
    (l : ∀ i, LimitBox C (g i)) (en : L ≤ R) :
    Represents t D readE readB (Transport.electric ∘ U) (Transport.magnetic ∘ U)
      (currentOf masses (charges e) R (slots (cropped L g))) 0 (lastE V J t) ∧
    Represents t D readB (-readE) (Transport.magnetic ∘ U) (-(Transport.electric ∘ U))
      0 (firstB Y h₀) (lastB V J h₀ t) := by
  obtain ⟨u,w,d,hu,hw⟩ := patch_constant k (MaxwellGroup.magnetic h₀)
  let j' := fun s => -J s + -w
  have i : IntegrableOn j' (Ioc 0 t) :=
    ((a.timeInt.mono_set (Ioc_subset_Ioc_right ht.2)).neg).add (integrableOn_const (by finiteness))
  have h (s) (hs : s ∈ Icc 0 T) : ∀ᵐ x, x ∈ D →
      readE (forced (V+u) j' s x) = lastE V J s x ∧
      readB (forced (V+u) j' s x) = lastB V J h₀ s x := by
    unfold j'
    rw [local_evolution hs a d]
    exact values_add _ _ hu
  have b' : ∀ᵐ x, x ∈ D → readE ((V+u) x) = 0 ∧ readB ((V+u) x) = firstB Y h₀ x := by
    filter_upwards [values_add V u hu,at_launch a (ht.1.trans ht.2) z,n] with x y j m hx
    rw [(y hx).1,(y hx).2,j hx,m hx,firstB]
    exact ⟨rfl,rfl⟩
  have rot := matches_data ht z a o
  constructor
  · refine ⟨V+u,j',i,b'.mono fun _ e hx => (e hx).1.symm,
      (h t ht).mono fun _ e hx => (e hx).1.symm,?_⟩
    filter_upwards [rot,ae_restrict_mem measurableSet_Ioc] with s hs m
    have sm : s ∈ Icc 0 T := ⟨m.1.le,m.2.trans ht.2⟩
    filter_upwards [hs,h s sm,residual (J s) w hw] with x hx y f hx'
    obtain ⟨a₁,a₂⟩ := hx hx'
    dsimp only [Function.comp_apply,j']
    rw [a₁,(y hx').1,(y hx').2,f hx',a₂,map_neg,neg_neg,source_read l en]
    exact ⟨rfl,rfl,rfl⟩
  · refine ⟨V+u,j',i,b'.mono fun _ e hx => (e hx).2.symm,
      (h t ht).mono fun _ e hx => (e hx).2.symm,?_⟩
    filter_upwards [rot,ae_restrict_mem measurableSet_Ioc] with s hs m
    have sm : s ∈ Icc 0 T := ⟨m.1.le,m.2.trans ht.2⟩
    filter_upwards [hs,h s sm,residual (J s) w hw] with x hx y f hx'
    obtain ⟨a₁,a₂⟩ := hx hx'
    dsimp only [Function.comp_apply,Pi.neg_apply,Pi.zero_apply,j']
    rw [a₁,(y hx').2,f hx',a₂,map_neg,neg_neg,source_pure]
    refine ⟨rfl,?_,rfl⟩
    exact congrArg Neg.neg (y hx').1.symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
