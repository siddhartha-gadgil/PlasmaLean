/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedPrincipalActual
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedLawActual

/-! # Entropy transfer without scattering -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Absorption
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction Translate
open scoped NNReal

variable {T η P₀ Λ : ℝ} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}
    {e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}

def component (η : ℝ) (W : ℝ → Y × Y → ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → Y → ℝ) (t : ℝ) (x : Y × Y) :=
  W t x * ψ (increment η (f t) x)

theorem component_int {ψ : ℝ → ℝ} {f : ℝ → Y → ℝ}
    (k : IsCompact S) (w : Confined T W)
    (o : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0) (η : ℝ)
    (c : Continuous ψ) (a : Confined T f) :
    Integrable (Function.uncurry (component η W ψ f))
      ((volume.restrict (Ioc 0 T)).prod volume) :=
  (w.mul ((a.increment_pair η).through c)).joint (k.prod k)
    fun t ht x hx => by simp [o t ht x hx]

theorem component_limit {ψ : ℝ → ℝ} {f : ℕ → ℝ → Y → ℝ} {g : ℝ → Y → ℝ}
    (k : IsCompact S) (w : Confined T W)
    (o : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, W t x = 0) (p : 0 < η)
    (c : Continuous ψ) (l : ∀ x y, |ψ x-ψ y| ≤ |x-y|)
    (a : ∀ n, Confined T (f n)) (b : Confined T g)
    (h : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ y in S, |f n t y-g t y|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x, component η W ψ (f n) t x) atTop
      (𝓝 (∫ t in Ioc 0 T, ∫ x, component η W ψ g t x)) := by
  have v := w.through continuous_abs
  have z : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, |W t x| = 0 :=
    fun t ht x hx => by rw [o t ht x hx,abs_zero]
  have u (n : ℕ) := component_int k w o η c (a n)
  have r := component_int k w o η c b
  apply paired_integral_limit u r
  refine paired_control (H:=fun n t x => |W t x| * |increment η (fun y => f n t y-g t y) x|)
    (fun n => (u n).sub r) (fun n => paired_abs_integrable k v z η ((a n).sub b))
    ?_ (paired_abs_limit k v z p (fun n => (a n).sub b) h)
  intro n t x
  rw [component,component,← mul_sub, abs_mul,← increment_sub]
  exact mul_le_mul_of_nonneg_left (l _ _) (abs_nonneg _)

theorem phi_one_cont : Continuous (phi 1) :=
  continuous_iff_continuousAt.mpr fun x => (phi_d one_pos x).continuousAt

theorem zero_start (a : Test T η P₀ Λ S W W') (p : 0 ≤ T) (l r₀ : Seed (charges e))
    (Z : ℝ) (i : Fin 6) (b : ScalePath) :
    Tendsto (fun j => ∫ x, W 0 x * phi 1 (increment η
      (averagedStart l r₀ Z i (b.a j*b.δ j) (b.δ j)) x)) atTop
      (𝓝 (∫ x, W 0 x * phi 1 (increment η (seedProfile l r₀ Z i) x))) := by
  have t : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,p⟩
  have w : Confined 1 (fun _ => W 0) := .joint_cont
    (a.continuous.comp (continuous_const.prodMk continuous_snd))
  have o : ∀ _ : ℝ, ∀ x ∉ S ×ˢ S, W 0 x = 0 :=
    fun _ x hx => (a.off 0 t x hx).1
  have u : Confined 1 (fun _ => seedProfile l r₀ Z i) := by
    obtain ⟨_,m,n⟩ := seedProfile_uniform l r₀
    exact Confined.of_bound ((seedProfile_meas l r₀ Z i).comp measurable_snd)
      fun _ _ => seedProfile_bound m n Z i
  let F := fun (j : ℕ) (_ : ℝ) => averagedStart l r₀ Z i (b.a j*b.δ j) (b.δ j)
  have v (j : ℕ) : Confined 1 (F j) := by
    have y := mul_pos (b.window j).1 (b.positive j)
    have e : F j = fun _ => sweep (seedProfile l r₀ Z i) (b.k j) :=
      funext fun _ => funext (seed_start l r₀ Z i y (b.positive j))
    rw [e]
    exact u.smooth (rectangle_smooth _ _).continuous (rectangle_compact y (b.positive j))
  have lim : Tendsto (fun n => ∫ _t in (Ioc 0 1 : Set ℝ), ∫ x in S,
      |F n 0 x - seedProfile l r₀ Z i x|) atTop (𝓝 0) := by
    simpa [F,averagedStart] using b.initial l r₀ Z i a.compact (Or.inl rfl)
  have r := component_limit a.compact w (fun s _ => o s) (a.band 0 t).width
    phi_one_cont (phi_lipschitz one_pos) v u lim
  simpa [component,F] using r

theorem zero_upper {W W' : Y × Y → ℝ} (w : ∀ x, 0 ≤ W x) (η b : ℝ)
    (F k U : Y → ℝ) (V : Y → Y) (Q E : Y → ℝ) (x : Y × Y) :
    pairedSpace η W W' (fun _ => 1) (fun y => softRate 0 b y.2) U V Q E
      (spinError F k (softRate 0 b)) x ≤
    adjoint 0 η W W' V x * phi 1 (increment η U x) +
      W x * |increment η Q x| + W x * |increment η E x| := by
  have z (j : Fin 3) : spinError F k (softRate 0 b) j = fun _ => 0 := by
    have h : sweep (weightedPhase (softRate 0 b) F) k = fun _ => 0 := by
      ext y
      simp [sweep,weightedPhase,softRate]
    ext y
    simp [spinError,h,rotation,softRate]
  have l (j : Fin 3) : increment η (spinError F k (softRate 0 b) j) x = 0 := by
    rw [z,increment]; simp
  simp only [pairedSpace,pairedCost,spinCost,l,adjoint,coefficient,softRate,
    zero_div,zero_mul,mul_zero,sub_zero,add_zero,Finset.sum_const_zero,
    fderiv_const_apply, show (0 : Y →L[ℝ] ℝ) (V x.1) = 0 from rfl]
  rw [add_assoc]
  exact add_le_add le_rfl (source_le (w x) one_pos)

variable (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

def transportWeight (i : Fin 6) (η : ℝ) (W W' : ℝ → Y × Y → ℝ) (t : ℝ) :=
  adjoint 0 η (W t) (W' t) (speciesFlow r i t)

theorem zero_transport (a : Test T η P₀ Λ S W W') (i : Fin 6)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : ∀ s, 0 < s → angle i s = 0)
    (low : ∀ x ∈ S, η ≤ ‖x.2‖) :
    -(∫ x, W 0 x * phi 1 (increment η (seedProfile l r₀ Z i) x)) ≤
      ∫ t in Ioc 0 T, ∫ x,
        (W' t x + fderiv ℝ (W t) x (pairedDrift (speciesFlow r i t) x)) *
          phi 1 (increment η (speciesPhase r i t) x) +
        W t x * |increment η (slice (Q i) t) x| := by
  have p := (a.band 0 ⟨le_rfl,r.pt.le⟩).width
  obtain ⟨R,u⟩ := a.compact.exists_bound_of_continuousOn
    (continuous_snd.continuousOn (s:=S))
  obtain ⟨b,sm,j,m⟩ := commutators r a.compact (half_pos p)
    (fun y hy => ⟨by linarith [low y hy],u y hy⟩) (fun _ => 0)
  have reg : Energy.Regular r (fun _ => 0) S b := ⟨j,m⟩
  have y (n : ℕ) := mul_pos (b.window n).1 (b.positive n)
  have off := fun t ht x hx => (a.off t ht x hx).1
  have w : Confined T W := .joint_cont a.continuous
  have v : Confined T (transportWeight r i η W W') :=
    a.confined_adjoint 0 (confined_flow r i)
  have z : ∀ t ∈ Icc 0 T, ∀ x ∉ S ×ˢ S, transportWeight r i η W W' t x = 0 :=
    fun t ht => a.adjoint_off 0 _ ht
  let U := fun n => averaged r i (b.a n*b.δ n) (b.δ n)
  let G := fun n t => sweep (slice (Q i) t) (b.k n)
  have c (n : ℕ) : Confined T (U n) := confined_average r i (y n) (b.positive n)
  have g (n : ℕ) : Confined T (G n) := (confined_source r src i).smooth
    (rectangle_smooth _ _).continuous (rectangle_compact (y n) (b.positive n))
  have h₁ := component_limit a.compact v z p phi_one_cont (phi_lipschitz one_pos)
    c (confined_phase r i) (by simpa only [pow_one,U,averaged,ScalePath.k] using b.phase r i a.compact (Or.inl rfl))
  have h₂ := component_limit a.compact w off p continuous_abs abs_abs_sub_abs_le
    g (confined_source r src i) (by simpa only [pow_one,G] using b.source src i a.compact (Or.inl rfl))
  obtain ⟨idrift,h₃⟩ := reg.paired_drift i a.compact a.continuous off p
  have full := (h₁.add h₂).add h₃
  rw [add_zero] at full
  have h₀ := zero_start a r.pt.le l r₀ Z i b
  have add {F G : ℝ → Y × Y → ℝ}
      (f : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 T)).prod volume))
      (g : Integrable (Function.uncurry G) ((volume.restrict (Ioc 0 T)).prod volume)) :
      (∫ t in Ioc 0 T, ∫ x, F t x) + (∫ t in Ioc 0 T, ∫ x, G t x) =
        ∫ t in Ioc 0 T, ∫ x, F t x + G t x :=
    (congrArg₂ (· + ·) (integral_prod _ f).symm (integral_prod _ g).symm).trans
      ((integral_add f g).symm.trans (integral_prod _ (f.add g)))
  rw [add (component_int a.compact v z η phi_one_cont (confined_phase r i))
    (component_int a.compact w off η continuous_abs (confined_source r src i))] at full
  refine le_trans (le_of_tendsto_of_tendsto h₀.neg full ?_) ?_
  case refine_2 => simp only [component,transportWeight,adjoint,coefficient,softRate,zero_div,zero_mul,add_zero,le_refl]
  filter_upwards with n
  have law₀ := realized_paired r src i (α:=0) (fun s hs => by rw [law s hs,zero_div])
    (y n) (b.positive n) η (R:=fun _ => 1) contDiff_const (fun _ => one_pos)
    (fun _ _ _ _ => rfl) a.continuous a.continuous_dt (a.compact.prod a.compact)
    a.off a.time a.terminal (fun t ht x o => le_trans (by linarith [sm n]) (a.center t ht x o))
    a.smooth
  have h := component_int a.compact v z η phi_one_cont (c n)
  have j := component_int a.compact w off η continuous_abs (g n)
  have k := idrift n
  let A := component η (transportWeight r i η W W') (phi 1) (U n)
  let B := component η W abs (G n)
  let Dn := fun t x => W t x * |increment η
    (driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t)) x|
  have plus := (congrArg (fun q => q + ∫ t in Ioc 0 T, ∫ x, Dn t x) (add h j)).trans
    (add (F:=fun t x => A t x+B t x) (G:=Dn) (h.add j) k)
  change -(∫ x, W 0 x * phi 1 (increment η
    (averagedStart l r₀ Z i (b.a n*b.δ n) (b.δ n)) x)) ≤ _
  rw [← law₀.law,plus]
  have I := (h.add j).add k
  refine integral_mono_ae law₀.time I.integral_prod_left ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,I.prod_right_ae] with t ht it
  have ht' := Ioc_subset_Icc_self ht
  have it' := (space_paired r src i 0 (y n) (b.positive n) η (R:=fun _ => 1)
    contDiff_const (fun _ => one_pos) (fun _ _ _ _ => rfl) a.continuous a.continuous_dt
    (a.compact.prod a.compact) a.off ht' (a.smooth _ ht')).1
  refine integral_mono it' it ?_
  intro x
  exact zero_upper (W':=W' t) (a.band t ht').nonneg η (b.δ n) (speciesPhase r i t)
    (b.k n) (U n t) (speciesFlow r i t) (G n t)
    (driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t)) x

/-- The enclosing compact set may meet zero momentum. The gap in the
test itself suffices to localize all the commutator estimates. -/
theorem zero_bound (a : Test T η P₀ Λ S W W') (i : Fin 6)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : ∀ s, 0 < s → angle i s = 0) :
    -(∫ x, W 0 x * phi 1 (increment η (seedProfile l r₀ Z i) x)) ≤
      ∫ t in Ioc 0 T, ∫ x,
        (W' t x + fderiv ℝ (W t) x (pairedDrift (speciesFlow r i t) x)) *
          phi 1 (increment η (speciesPhase r i t) x) +
        W t x * |increment η (slice (Q i) t) x| := by
  let A := S ∩ {y : Y | η ≤ ‖y.2‖}
  have k : IsCompact A := a.compact.inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have o : ∀ t ∈ Icc 0 T, ∀ x ∉ A ×ˢ A, W t x = 0 ∧ W' t x = 0 := by
    intro t ht x hx
    by_cases e : x ∈ S ×ˢ S
    · by_contra! h
      have g := le_min_iff.mp (a.center t ht x (or_iff_not_imp_left.mpr
        (fun j => h (not_ne_iff.mp j))))
      exact hx ⟨⟨e.1,g.1⟩,⟨e.2,g.2⟩⟩
    exact a.off t ht x e
  have b : Test T η P₀ Λ A W W' := ⟨k,o,a.center,a.band,a.terminal,a.smooth,
    a.time,a.continuous,a.continuous_dt,a.gradient,a.lap⟩
  exact zero_transport r b i src law (fun _ hy => hy.2)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Absorption
