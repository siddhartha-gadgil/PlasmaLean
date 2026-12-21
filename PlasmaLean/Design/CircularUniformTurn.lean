/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularJoint
public import PlasmaLean.Design.CircularUniformCubic

/-! # Uniform angular and radial expansion on the magnetic ellipse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p (2*π)} {Q H C W V : Plane → Plane}

theorem ellipse_compact (A B : ℝ) : IsCompact (Set.range (ellipse A B)) := by
  have per : Function.Periodic (ellipse A B) (2*π) := by
    intro x
    simp [ellipse,ellipseX,ellipseY]
  exact per.compact_of_continuous (by positivity) (by unfold ellipse ellipseX ellipseY; fun_prop)

theorem uniform_on {S : Set Plane} (hs : IsCompact S) (P : ℝ → Plane → Prop)
    (h : ∀ z ∈ S, ∀ᶠ x in (𝓝[≠] (0:ℝ)) ×ˢ 𝓝 z, P x.1 x.2) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S, P e z := by
  have m : {x : ℝ × Plane | P x.1 x.2} ∈ (𝓝[≠] (0:ℝ)) ×ˢ 𝓝ˢ S :=
    hs.mem_prod_nhdsSet_of_forall h
  obtain ⟨s,hs',t,ht,u⟩ := Filter.mem_prod_iff.mp m
  filter_upwards [hs'] with e he z hz
  exact u (show (e,z) ∈ s ×ˢ t from ⟨he,subset_of_mem_nhdsSet ht hz⟩)

theorem Normalizes.predicted {ι : Type*} {l : Filter ι} {e : ι → ℝ} {Z : ι → Plane}
    {z : Plane} (n : g.Normalizes Q H C)
    (he : Tendsto e l (𝓝[≠] 0)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (e i)⁻¹ • prediction Q H (Z i) (e i)) l (𝓝 (monodromy z)) := by
  have hi := he.mono_right nhdsWithin_le_nhds
  have cm : Continuous monodromy := by unfold monodromy X Y Rotation.u Rotation.v; fun_prop
  have t := (((cm.tendsto _).comp hz).add
    (hi.smul ((cm.tendsto _).comp (((quadratic_cont n.1).tendsto _).comp hz)))).add
    ((hi.pow 2).smul ((cm.tendsto _).comp ((n.2.1.tendsto _).comp hz)))
  simp only [zero_pow (by norm_num : 2 ≠ 0),zero_smul,add_zero] at t
  apply t.congr'
  filter_upwards [he.eventually self_mem_nhdsWithin] with i hn
  change e i ≠ 0 at hn
  simp only [prediction,chart,Function.comp_apply,quadratic_smul n.1,n.2.2.1,monodromy_add,
    monodromy_smul,smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [show (e i)⁻¹*e i^2 = e i by field_simp,show (e i)⁻¹*e i^3 = e i^2 by field_simp]

def energy (A B : ℝ) (x : Plane) := ellipseDot A B x x / 2

def radialShift (g : Flow p (2*π)) (Q H : Plane → Plane) (A B : ℝ) (z : Plane) (e : ℝ) :=
  energy A B (chart Q H (g.turn z e)) - energy A B (prediction Q H z e)

private theorem radial_limit {ι : Type*} {l : Filter ι} {e : ι → ℝ}
    (he : Tendsto e l (𝓝[≠] 0)) (A B : ℝ) (X Y : ι → Plane) (v w : Plane)
    (hx : Tendsto (fun i => (e i)⁻¹ • X i) l (𝓝 v))
    (hw : Tendsto (fun i => (e i^3)⁻¹ • (Y i-X i)) l (𝓝 w)) :
    Tendsto (fun i => (energy A B (Y i)-energy A B (X i))/e i^4) l
      (𝓝 (ellipseDot A B v w)) := by
  have hi := he.mono_right nhdsWithin_le_nhds
  have c : Continuous (fun z : Plane × Plane => ellipseDot A B z.1 z.2) := by
    unfold ellipseDot; fun_prop
  have a := (c.tendsto (v,w)).comp (hx.prodMk_nhds hw)
  have b := (c.tendsto (w,w)).comp (hw.prodMk_nhds hw)
  have t := a.add (((hi.pow 2).mul b).div_const 2)
  simp only [zero_pow (by norm_num : 2 ≠ 0),zero_mul,zero_div,add_zero] at t
  apply t.congr'
  filter_upwards [he.eventually self_mem_nhdsWithin] with i hn
  change e i ≠ 0 at hn
  simp only [energy,Function.comp_apply,ellipseDot,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  field_simp
  ring

/-- The error tolerance works with one punctured interval of amplitudes
for every launch direction, simultaneously for phase and energy. -/
def UniformTurn (g : Flow p (2*π)) (Q H : Plane → Plane) (A B τ ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ α : ℝ, let z := ellipse A B α
    0 < ellipseDot A B (prediction Q H z e) (chart Q H (g.turn z e)) ∧
    |g.phase Q H A B α e / e^2 - τ| < δ ∧ |g.radialShift Q H A B z e / e^4 - ρ| < δ

theorem ConstantPhase.uniform {A B τ : ℝ} (h : g.ConstantPhase A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ha : (5/2+3)*B/omega=A)
    (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) :
    ∃ Q H D ρ, g.Normalizes Q H D ∧ CubicMap H ∧ CubicMap D ∧
      (∀ z, D (monodromy z) = monodromy (D z)) ∧ g.UniformTurn Q H A B τ ρ ∧
      ∀ α : ℝ, let z := ellipse A B α
        ellipseDot A B (monodromy z) (D z) = ρ ∧ pairing z.1 z.2 (D z) = 2*τ := by
  obtain ⟨W,V,hw,hv,est⟩ := g.uniform_cubic hh hp
  have ex : g.Expansion W V := ⟨hw,hv,est⟩
  obtain ⟨Q,H,D,ρ,n,ch,cd,comm,val⟩ := h
  refine ⟨Q,H,D,ρ,n,ch,cd,comm,?_,fun α => ⟨(val α).1,(val α).2.1⟩⟩
  intro δ hδ
  let P := fun (e : ℝ) (z : Plane) =>
    0 < ellipseDot A B (prediction Q H z e) (chart Q H (g.turn z e)) ∧
    |angle A B (prediction Q H z e) (chart Q H (g.turn z e))/e^2 - τ| < δ ∧
    |g.radialShift Q H A B z e / e^4 - ρ| < δ
  suffices ev : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ Set.range (ellipse A B), P e z from
    ev.mono fun _ he α => he _ ⟨α,rfl⟩
  apply uniform_on (ellipse_compact A B) P
  rintro _ ⟨α,rfl⟩
  let z := ellipse A B α
  let L := (𝓝[≠] (0:ℝ)) ×ˢ 𝓝 z
  have he : Tendsto Prod.fst L (𝓝[≠] 0) := tendsto_fst
  have hz : Tendsto Prod.snd L (𝓝 z) := tendsto_snd
  have hx := n.predicted he hz
  have hy := n.joint ex he hz
  let Y := fun x : ℝ × Plane => chart Q H (g.turn x.2 x.1)
  obtain ⟨pos,ph⟩ := phase_limit he A B _ Y _ _ (ellipse_unit A B ha hb hd α) hx hy
  have dr := radial_limit he A B _ Y _ _ hx hy
  have v : ( (monodromy z).2 * (D z).1 - (monodromy z).1 * (D z).2 ) / 2 = τ := by
    change pairing z.1 z.2 (D z) / 2 = τ
    rw [(val α).2.1]
    ring
  rw [v] at ph
  rw [(val α).1] at dr
  filter_upwards [pos,Metric.tendsto_nhds.mp ph δ hδ,Metric.tendsto_nhds.mp dr δ hδ]
    with i a b c
  rw [Real.dist_eq] at b c
  exact ⟨a,b,c⟩

end PlasmaLean.Circular.Construction.Flow
