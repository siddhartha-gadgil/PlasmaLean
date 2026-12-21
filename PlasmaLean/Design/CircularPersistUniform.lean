/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistJoint
public import PlasmaLean.Design.CircularPersistFilter

/-! # Uniform first derivative estimates on compact launch sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {B₀ : Space → Space} {T : ℝ} {U V : Set Space} {K : Set Plane}

def Stable (B₀ : Space → Space) (T : ℝ) (V : Set Space) (K : Set Plane) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ B : Space → Space, VacuumField V B →
    (∀ x ∈ V, dist (B x) (B₀ x) < δ ∧ dist (fderiv ℝ B x) (fderiv ℝ B₀ x) < δ) →
    ∀ a ∈ K, Travels V B T a ∧ AnalyticAt ℝ (back B T) a ∧
      dist (back B T a) (back B₀ T a) < ε ∧
      dist (fderiv ℝ (back B T) a) (fderiv ℝ (back B₀ T) a) < ε

private theorem compact_ev {α : Type*} {l : Filter α} {P : α → Plane → Prop}
    (cp : IsCompact K) (ev : ∀ a ∈ K, ∀ᶠ z in l ×ˢ 𝓝 a, P z.1 z.2) :
    ∀ᶠ i in l, ∀ a ∈ K, P i a := by
  apply cp.induction_on (p := fun S => ∀ᶠ i in l, ∀ a ∈ S, P i a)
  · exact Eventually.of_forall fun _ _ h => h.elim
  · exact fun _ _ sub h => h.mono fun _ e _ ha => e _ (sub ha)
  · intro A B h k
    filter_upwards [h,k] with i hi ki a ha
    exact ha.elim (hi a) (ki a)
  · intro a ha
    obtain ⟨p,hp,q,hq,pq⟩ := eventually_prod_iff.mp (ev a ha)
    exact ⟨{x | q x},mem_nhdsWithin_of_mem_nhds hq,hp.mono fun _ h _ k => pq h k⟩

private theorem fixed {ι : Type*} {l : Filter ι} {E : Type} [MetricSpace E] (f : Space → E) :
    TendstoUniformlyOn (fun _ : ι => f) f l U :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
    Eventually.of_forall fun _ _ _ => by simpa using pe

theorem stable (pt : 0 ≤ T) (v₀ : VacuumField U B₀) (ov : IsOpen V)
    (cp : IsCompact K) (ok : ∀ a ∈ K, Travels (U ∩ V) B₀ T a) : Stable B₀ T V K := by
  intro ε pe
  apply fields_mem
  apply compact_ev cp
  intro a ha
  obtain ⟨y,y0,_,hy⟩ := ok a ha
  have path : Path B₀ T a y := by
    refine ⟨y0,fun t ht => ⟨(hy t ht).1,speed_smooth ?_ (hy t ht).2.2⟩⟩
    exact (v₀.contDiffOn.contDiffAt (v₀.isOpen.mem_nhds (hy t ht).2.1.1)).of_le (by norm_num)
  let l := fields B₀ V ×ˢ 𝓝 a
  have tz : Tendsto Prod.snd l (𝓝 a) := tendsto_snd
  have ti : Tendsto Prod.fst l (fields B₀ V) := tendsto_fst
  have u := fun t ht => (hy t ht).2.1.1
  have v := fun t ht => (hy t ht).2.1.2
  have p := fun t ht => (hy t ht).2.2
  have val : TendstoUniformlyOn Prod.fst B₀ l V :=
    Metric.tendstoUniformlyOn_iff.mpr fun e h =>
      ti.eventually (Metric.tendstoUniformlyOn_iff.mp fields_val e h)
  have der : TendstoUniformlyOn (fun z => fderiv ℝ z.1) (fderiv ℝ B₀) l V :=
    Metric.tendstoUniformlyOn_iff.mpr fun e h =>
      ti.eventually (Metric.tendstoUniformlyOn_iff.mp fields_der e h)
  obtain ⟨ev,b,d⟩ := joint pt path v₀ ov u v p (ti.eventually fields_vac) val der tz
  obtain ⟨_,c,e⟩ := joint pt path v₀ v₀.isOpen u u p (Eventually.of_forall fun _ => v₀)
    (fixed B₀) (fixed (fderiv ℝ B₀)) tz
  have k := b.dist c
  have m := d.dist e
  rw [dist_self] at k m
  filter_upwards [ev,k.eventually (gt_mem_nhds pe),m.eventually (gt_mem_nhds pe)]
    with i hi r s using ⟨hi.1,hi.2,r,s⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
