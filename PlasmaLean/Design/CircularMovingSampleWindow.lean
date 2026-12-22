/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFit
public import PlasmaLean.Design.CircularMovingSampleFamily

/-! # A fixed range of real and complex metric coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

open MetricData.RealBounds

open MetricSheet

theorem marked_sample {t m M β N μ y s : ℝ} {S : MetricSheet t m M β}
    (pm : 0 < μ) (mark : ∃ (K B : Map3) (h : MarkedSeed K B y β), S.g = induced K B ∧ S.F = h.F)
    (data : ∀ v ∈ Newton.strip s, S.SampleAt N μ v) : S.MarkedStrip y s := by
  refine ⟨mark,?_⟩
  intro v hv
  obtain ⟨h,a,b,c,e,p,q⟩ := data v hv
  have reg : S.packet v ∈ Packet.region N μ := h.1.1
  have nz : S.f.c v ≠ 0 := norm_pos_iff.mp (pm.trans_le h.1.2)
  have ok := Packet.region_valid pm _ reg
  refine ⟨⟨a,b,c,e,nz,?_⟩,⟨a,b,c,e,nz,ok.2.1⟩,p,q⟩
  simpa [Packet.before,Packet.det,Packet.mom,packet,ComplexMetric.disc,ComplexMetric.level,
    ComplexMetric.det] using ok.1

def SampleWindow (K : ℝ → Map3) (G : Space → Space) (W : Set ℝ)
    (t β ρ B r N μ L s : ℝ) :=
  ∃ S : ℝ → MetricSheet t (lower ρ B) (upper B r) β,
    (∀ x ∈ W, (S x).g = induced (K x) (G ∘ K x) ∧ (S x).r = r ∧
      (S x).g.RealBounds (S x).F ρ B ∧
      (∃ h : MarkedSeed (K x) (G ∘ K x) x β, (S x).F = h.F) ∧
      (S x).Periodic ∧ ∀ v ∈ Newton.strip s, (S x).SampleAt N μ v) ∧
    ∀ x ∈ W, ∀ y ∈ W, y < x → ∀ v ∈ Newton.strip s,
      ‖(S x).sample v 0 1 - (S y).sample v 0 1‖ ≤ (x-y)*L

theorem sample_window {K : ℝ → Map3} {G : Space → Space} {W : Set ℝ} {J : ℝ → Label}
    {t β ρ B r s : ℝ} (ne : W.Nonempty)
    (mark : ∀ x ∈ W, ∃ h : MarkedSeed (K x) (G ∘ K x) x β, J x = h.F)
    (data : PeriodicData W (fun y => induced (K y) (G ∘ K y)) J s)
    (bd : ∀ y ∈ W, (induced (K y) (G ∘ K y)).RealBounds (J y) ρ B)
    (ps : 0 < s) (pρ : 0 < ρ) (pb : 0 < B) (pr : 0 < r) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ s' N μ L : ℝ, 0 < s' ∧ 0 < μ ∧ 1 ≤ L ∧ SampleWindow K G W t β ρ B r N μ L s' := by
  have get (y) (hy : y ∈ W) :
      ∃ S : MetricSheet t (lower ρ B) (upper B r) β,
        S.g = induced (K y) (G ∘ K y) ∧ S.F = J y ∧ S.r = r ∧
        S.f = periodicMetric S.g ∧ S.P = periodicComponent J (1,0) y ∧
        S.Q = periodicComponent J (0,1) y := by
    obtain ⟨h,e⟩ := mark y hy
    obtain ⟨ext,_,lift,_⟩ := data.2.2.2 y hy
    have real := bd y hy
    rw [e] at real lift
    exact ⟨sheet h real pρ pb ht pr ext lift,rfl,e.symm,rfl,rfl,rfl,rfl⟩
  obtain ⟨x,hx⟩ := ne
  have : Nonempty (MetricSheet t (lower ρ B) (upper B r) β) := ⟨(get x hx).choose⟩
  choose! S hs using get
  have real (y) (hy : y ∈ W) : (S y).g.RealBounds (S y).F ρ B := by
    rw [(hs y hy).1,(hs y hy).2.1]
    exact bd y hy
  have lift : PeriodicData W (fun y => (S y).g) (fun y => (S y).F) s := by
    obtain ⟨⟨a,b,c,e⟩,p,q,reg⟩ := data
    have copy {f g : ℝ → Angular} (h : SweepLip W (Newton.strip s) f) (eq : EqOn g f W) :
        SweepLip W (Newton.strip s) g := by
      obtain ⟨C,pc,k,l⟩ := h
      exact ⟨C,pc,fun i hi => by rw [eq hi]; exact k i hi,
        fun i hi j hj => by rw [eq hi,eq hj]; exact l i hi j hj⟩
    refine ⟨⟨copy a ?_,copy b ?_,copy c ?_,copy e ?_⟩,copy p ?_,copy q ?_,?_⟩
    all_goals intro y hy
    all_goals simp only [Function.comp_apply,periodicComponent,(hs y hy).1,(hs y hy).2.1]
    exact reg y hy
  obtain ⟨s',N,μ,L,p,_,pm,pl,an,lip⟩ := lift.sample_family S ps pρ pb ht real (by
    intro y hy
    simpa only [periodicComponent,(hs y hy).2.1] using (hs y hy).2.2.2)
  refine ⟨s',N,μ,L,p,pm,pl,S,?_,lip⟩
  intro y hy
  obtain ⟨a,e,h,_⟩ := hs y hy
  exact ⟨a,h,real y hy,by rw [e]; exact mark y hy,an y hy⟩

end PlasmaLean.Circular.Construction.Flow
