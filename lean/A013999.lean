/-
OEIS A013999.  Conjecture (M. Rubey, 2023): A013999(n) is the number of acyclic orientations of
the complement of the path graph (on n+1 vertices).  Proof on paper: Fav 5.2,
research/OEIS-Q3/fav-5.2/PROOFS.md, section 1 (via Stanley's theorem).  Formalization: Opus C,
by a different, elementary route (no chromatic polynomial):

1. For ANY graph G and finite vertex set U (`AO_rec`):
     AO(G[U]) = Σ_{∅ ≠ S ⊆ U independent} (-1)^{|S|+1} AO(G[U \ S]),
   because every acyclic orientation has a source (`exists_source`), and the orientations in
   which all vertices of an independent S are sources correspond to the acyclic orientations of
   G[U \ S] (`count_sources`); inclusion–exclusion over the set of sources.
2. For the complement of the path (adjacency |i - j| ≥ 2 on ℕ, `Hn`) the independent sets are
   {x} and {x, x+1}; the matching sum f(U) = Σ_L (-1)^{|L|} (|U| - |L|)! over matchings L of the
   path on U satisfies the same recursion (`fM_rec`), so AO = f (`AO_Hn`).
3. The path on m vertices has C(m-k, k) matchings with k edges (`numM`).

Definitions:
* an orientation of G[U] is a set D of arcs giving every edge of G[U] exactly one direction and
  containing nothing else (`IsOrient`); it is acyclic if the relation D has no cycle,
  ¬ TransGen D v v (`Acyc`); `numAcyclicOrientations G` counts them for U = all vertices;
* the graph of the entry is `(SimpleGraph.pathGraph m)ᶜ` on `Fin m`;
* A013999: the name of the entry ("From applying the 'rational mean' to the number e") refers to
  a construction whose source is no longer available, so, as in PROOFS.md, the sequence is taken
  in the form of E. Munarini's formula recorded in the entry,
     a(n) = Σ_{k=0}^{⌊(n+1)/2⌋} C(n-k+1, k) (-1)^k (n-k+1)!,
  which reproduces the data (`A013999_data`).

Main result: `oeis_A013999 (n) : (numAcyclicOrientations (pathGraph (n+1))ᶜ : ℤ) = A013999 n`.
-/
import Mathlib

open Finset Classical

namespace A013999

/-! ## 1. Acyclic orientations of an induced subgraph, and the source recursion -/

section General

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)


/-- D orients G[U]: every edge of G[U] gets exactly one direction, and D has no other arcs. -/
def IsOrient (U : Finset V) (D : Finset (V × V)) : Prop :=
  (∀ p ∈ D, p.1 ∈ U ∧ p.2 ∈ U ∧ G.Adj p.1 p.2) ∧
  (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ((u, v) ∈ D ∨ (v, u) ∈ D)) ∧
  (∀ u v, (u, v) ∈ D → (v, u) ∉ D)

/-- D has no directed cycle. -/
def Acyc (D : Finset (V × V)) : Prop := ∀ v, ¬ Relation.TransGen (fun a b => (a, b) ∈ D) v v

/-- The acyclic orientations of G[U]. -/
noncomputable def AOs (U : Finset V) : Finset (Finset (V × V)) :=
  (U ×ˢ U).powerset.filter (fun D => IsOrient G U D ∧ Acyc D)

noncomputable def AO (U : Finset V) : ℕ := (AOs G U).card

/-- The number of acyclic orientations of a finite graph. -/
noncomputable def numAcyclicOrientations [Fintype V] : ℕ := AO G Finset.univ

theorem mem_AOs {U : Finset V} {D : Finset (V × V)} : D ∈ AOs G U ↔ IsOrient G U D ∧ Acyc D := by
  unfold AOs
  rw [mem_filter, mem_powerset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun p hp => ?_, h⟩
    obtain ⟨h1, h2, -⟩ := h.1.1 p hp
    exact mem_product.2 ⟨h1, h2⟩

theorem exists_source {U : Finset V} {D : Finset (V × V)} (hD : D ∈ AOs G U) (hU : U.Nonempty) :
    ∃ v ∈ U, ∀ u, (u, v) ∉ D := by
  obtain ⟨⟨h1, -, -⟩, hac⟩ := (mem_AOs G).1 hD
  let pred : V → Finset V :=
    fun v => U.filter (fun u => Relation.TransGen (fun a b => (a, b) ∈ D) u v)
  obtain ⟨v, hv, hmin⟩ := U.exists_min_image (fun v => (pred v).card) hU
  refine ⟨v, hv, fun u huv => ?_⟩
  have hu : u ∈ U := (h1 _ huv).1
  have hss : pred u ⊆ pred v := by
    intro w hw
    simp only [pred, mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.tail huv⟩
  have hsub : pred u ⊂ pred v := by
    rw [Finset.ssubset_iff_of_subset hss]
    refine ⟨u, ?_, ?_⟩
    · simp only [pred, mem_filter]; exact ⟨hu, Relation.TransGen.single huv⟩
    · simp only [pred, mem_filter, not_and]; intro _; exact hac u
  have := card_lt_card hsub
  have := hmin u hu
  omega

/-- The orientations in which every vertex of an independent S ⊆ U is a source correspond to the
acyclic orientations of G[U \ S]. -/
theorem count_sources (U S : Finset V) (hSU : S ⊆ U) (hind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) :
    ((AOs G U).filter (fun D => ∀ s ∈ S, ∀ u, (u, s) ∉ D)).card = AO G (U \ S) := by
  set ext : Finset (V × V) := (S ×ˢ (U \ S)).filter (fun p => G.Adj p.1 p.2) with hext
  have mem_ext : ∀ p, p ∈ ext ↔ p.1 ∈ S ∧ p.2 ∈ U ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
    intro p; simp only [hext, mem_filter, mem_product, mem_sdiff]; tauto
  apply card_nbij' (fun D => D.filter (fun p => p.1 ∉ S ∧ p.2 ∉ S)) (fun D' => D' ∪ ext)
  · intro D hD
    simp only [coe_filter, Set.mem_setOf_eq] at hD
    obtain ⟨hD, hsrc⟩ := hD
    obtain ⟨⟨o1, o2, o3⟩, hac⟩ := (mem_AOs G).1 hD
    simp only [mem_coe]
    rw [mem_AOs]
    refine ⟨⟨fun p hp => ?_, fun u hu v hv huv => ?_, fun u v h1 h2 => ?_⟩, fun v hv => ?_⟩
    · rw [mem_filter] at hp
      obtain ⟨a, b, c⟩ := o1 p hp.1
      exact ⟨mem_sdiff.2 ⟨a, hp.2.1⟩, mem_sdiff.2 ⟨b, hp.2.2⟩, c⟩
    · rw [mem_sdiff] at hu hv
      rcases o2 u hu.1 v hv.1 huv with h | h
      · left; exact mem_filter.2 ⟨h, hu.2, hv.2⟩
      · right; exact mem_filter.2 ⟨h, hv.2, hu.2⟩
    · exact (mem_filter.1 h2).1 |> fun h => o3 u v (mem_filter.1 h1).1 h
    · exact hac v (Relation.TransGen.mono (fun a b h => (mem_filter.1 h).1) v v hv)
  · intro D' hD'
    simp only [mem_coe] at hD'
    obtain ⟨⟨o1, o2, o3⟩, hac⟩ := (mem_AOs G).1 hD'
    -- no arc of D' ∪ ext ends in S
    have hin : ∀ a b, (a, b) ∈ D' ∪ ext → b ∉ S := by
      intro a b h
      rcases mem_union.1 h with h | h
      · exact (mem_sdiff.1 (o1 _ h).2.1).2
      · exact ((mem_ext _).1 h).2.2.1
    simp only [coe_filter, Set.mem_setOf_eq]
    refine ⟨(mem_AOs G).2 ⟨⟨fun p hp => ?_, fun u hu v hv huv => ?_, fun u v h1 h2 => ?_⟩, ?_⟩, ?_⟩
    · rcases mem_union.1 hp with h | h
      · obtain ⟨a, b, c⟩ := o1 p h
        exact ⟨(mem_sdiff.1 a).1, (mem_sdiff.1 b).1, c⟩
      · obtain ⟨a, b, -, c⟩ := (mem_ext _).1 h
        exact ⟨hSU a, b, c⟩
    · by_cases hus : u ∈ S <;> by_cases hvs : v ∈ S
      · exact absurd huv (hind u hus v hvs)
      · left; exact mem_union.2 (Or.inr ((mem_ext _).2 ⟨hus, hv, hvs, huv⟩))
      · right; exact mem_union.2 (Or.inr ((mem_ext _).2 ⟨hvs, hu, hus, huv.symm⟩))
      · rcases o2 u (mem_sdiff.2 ⟨hu, hus⟩) v (mem_sdiff.2 ⟨hv, hvs⟩) huv with h | h
        · left; exact mem_union.2 (Or.inl h)
        · right; exact mem_union.2 (Or.inl h)
    · rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · exact o3 u v h1 h2
      · exact (mem_sdiff.1 (o1 _ h1).2.1).2 ((mem_ext _).1 h2).1
      · exact ((mem_ext _).1 h1).1 |> fun h => (mem_sdiff.1 (o1 _ h2).2.1).2 h
      · exact ((mem_ext _).1 h1).2.2.1 ((mem_ext _).1 h2).1
    · intro v hv
      -- a cycle avoids S, hence lies in D'
      have key : ∀ x y, Relation.TransGen (fun a b => (a, b) ∈ D' ∪ ext) x y → x ∉ S →
          Relation.TransGen (fun a b => (a, b) ∈ D') x y := by
        intro x y h
        induction h with
        | single hab =>
          intro hx
          rcases mem_union.1 hab with h | h
          · exact Relation.TransGen.single h
          · exact absurd ((mem_ext _).1 h).1 hx
        | tail hab hbc ih =>
          intro hx
          refine (ih hx).tail ?_
          rcases mem_union.1 hbc with h | h
          · exact h
          · exact absurd ((mem_ext _).1 h).1 (by
              obtain ⟨c, -, h'⟩ := Relation.TransGen.tail'_iff.1 hab
              exact hin _ _ h')
      have hvS : v ∉ S := by
        obtain ⟨c, -, h⟩ := Relation.TransGen.tail'_iff.1 hv
        exact hin _ _ h
      exact hac v (key v v hv hvS)
    · intro s hs u h
      exact hin u s h hs
  · intro D hD
    simp only [coe_filter, Set.mem_setOf_eq] at hD
    obtain ⟨hD, hsrc⟩ := hD
    obtain ⟨⟨o1, o2, o3⟩, -⟩ := (mem_AOs G).1 hD
    ext p
    simp only [mem_union, mem_filter, mem_ext]
    constructor
    · rintro (⟨h, -⟩ | ⟨h1, h2, h3, h4⟩)
      · exact h
      · rcases o2 p.1 (hSU h1) p.2 h2 h4 with h | h
        · exact h
        · exact absurd h (hsrc p.1 h1 p.2)
    · intro h
      by_cases h1 : p.1 ∈ S
      · right
        have h2 : p.2 ∉ S := fun h2 => hsrc p.2 h2 p.1 h
        obtain ⟨-, b, c⟩ := o1 p h
        exact ⟨h1, b, h2, c⟩
      · left
        exact ⟨h, h1, fun h2 => hsrc p.2 h2 p.1 h⟩
  · intro D' hD'
    simp only [mem_coe] at hD'
    obtain ⟨⟨o1, -, -⟩, -⟩ := (mem_AOs G).1 hD'
    ext p
    simp only [mem_filter, mem_union, mem_ext]
    constructor
    · rintro ⟨h | ⟨h1, -⟩, h2, -⟩
      · exact h
      · exact absurd h1 h2
    · intro h
      obtain ⟨a, b, -⟩ := o1 p h
      exact ⟨Or.inl h, (mem_sdiff.1 a).2, (mem_sdiff.1 b).2⟩

theorem count_dependent (U S : Finset V) (hSU : S ⊆ U) (a b : V) (ha : a ∈ S) (hb : b ∈ S)
    (hab : G.Adj a b) :
    ((AOs G U).filter (fun D => ∀ s ∈ S, ∀ u, (u, s) ∉ D)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro D hD hsrc
  obtain ⟨⟨-, o2, -⟩, -⟩ := (mem_AOs G).1 hD
  rcases o2 a (hSU ha) b (hSU hb) hab with h | h
  · exact hsrc b hb a h
  · exact hsrc a ha b h

theorem sum_nonempty_powerset (T : Finset V) (hT : T.Nonempty) :
    ∑ S ∈ T.powerset.filter (fun S => S.Nonempty), (-1 : ℤ) ^ (S.card + 1) = 1 := by
  have h := sum_powerset_neg_one_pow_card (x := T)
  rw [if_neg hT.ne_empty, ← sum_filter_add_sum_filter_not _ (fun S => S.Nonempty)] at h
  have h0 : T.powerset.filter (fun S => ¬ S.Nonempty) = {∅} := by
    ext S
    simp only [mem_filter, mem_powerset, mem_singleton, not_nonempty_iff_eq_empty]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨empty_subset _, rfl⟩
  rw [h0, sum_singleton, card_empty, pow_zero] at h
  have : ∑ S ∈ T.powerset.filter (fun S => S.Nonempty), (-1 : ℤ) ^ (S.card + 1) =
      -∑ S ∈ T.powerset.filter (fun S => S.Nonempty), (-1 : ℤ) ^ S.card := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro S _; ring
  rw [this]; linarith

/-- The source recursion, for any graph. -/
theorem AO_rec (U : Finset V) (hU : U.Nonempty) :
    (AO G U : ℤ) = ∑ S ∈ U.powerset.filter (fun S => S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b),
      (-1 : ℤ) ^ (S.card + 1) * AO G (U \ S) := by
  set A := AOs G U
  set src : Finset (V × V) → Finset V := fun D => U.filter (fun v => ∀ u, (u, v) ∉ D)
  set P := U.powerset.filter (fun S => S.Nonempty)
  -- step 1
  have h1 : (AO G U : ℤ) = ∑ D ∈ A, ∑ S ∈ P, if S ⊆ src D then (-1 : ℤ) ^ (S.card + 1) else 0 := by
    have : ∀ D ∈ A, (∑ S ∈ P, if S ⊆ src D then (-1 : ℤ) ^ (S.card + 1) else 0) = 1 := by
      intro D hD
      rw [← sum_filter]
      have hP : P.filter (fun S => S ⊆ src D) = (src D).powerset.filter (fun S => S.Nonempty) := by
        ext S
        simp only [P, src, mem_filter, mem_powerset]
        constructor
        · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
        · rintro ⟨h', h⟩; exact ⟨⟨h'.trans (filter_subset _ _), h⟩, h'⟩
      rw [hP]
      obtain ⟨v, hv, hsv⟩ := exists_source G hD hU
      exact sum_nonempty_powerset _ ⟨v, mem_filter.2 ⟨hv, hsv⟩⟩
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [h1, sum_comm]
  -- step 2
  have h2 : ∀ S ∈ P, (∑ D ∈ A, if S ⊆ src D then (-1 : ℤ) ^ (S.card + 1) else 0) =
      if ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b then (-1 : ℤ) ^ (S.card + 1) * AO G (U \ S) else 0 := by
    intro S hS
    have hSU : S ⊆ U := mem_powerset.1 (mem_filter.1 hS).1
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hf : A.filter (fun D => S ⊆ src D) = A.filter (fun D => ∀ s ∈ S, ∀ u, (u, s) ∉ D) := by
      apply filter_congr
      intro D _
      simp only [src]
      constructor
      · intro h s hs; exact (mem_filter.1 (h hs)).2
      · intro h s hs; exact mem_filter.2 ⟨hSU hs, h s hs⟩
    rw [hf]
    split_ifs with hind
    · rw [count_sources G U S hSU hind]
    · push Not at hind
      obtain ⟨a, ha, b, hb, hab⟩ := hind
      rw [count_dependent G U S hSU a b ha hb hab]; simp
  rw [sum_congr rfl h2, ← sum_filter, filter_filter]

/-- Transport along an embedding of vertex sets. -/
theorem AO_map {W : Type*} [DecidableEq W] (G' : SimpleGraph W) (φ : V ↪ W)
    (hadj : ∀ a b, G.Adj a b ↔ G'.Adj (φ a) (φ b)) (U : Finset V) :
    AO G U = AO G' (U.map φ) := by
  have hinj := φ.injective
  let ψ : V × V ↪ W × W := φ.prodMap φ
  have hψ : ∀ p : V × V, ψ p = (φ p.1, φ p.2) := fun p => rfl
  -- transport of TransGen
  have tg1 : ∀ (D : Finset (V × V)) x y, Relation.TransGen (fun a b => (a, b) ∈ D) x y →
      Relation.TransGen (fun a b => (a, b) ∈ D.map ψ) (φ x) (φ y) := by
    intro D x y h
    exact Relation.TransGen.lift φ
      (fun a b hab => show (φ a, φ b) ∈ D.map ψ from mem_map.2 ⟨(a, b), hab, rfl⟩) x y h
  have tg2 : ∀ (D : Finset (V × V)) x y,
      Relation.TransGen (fun a b => (a, b) ∈ D.map ψ) x y →
      ∃ a b, φ a = x ∧ φ b = y ∧ Relation.TransGen (fun a b => (a, b) ∈ D) a b := by
    intro D x y h
    induction h with
    | single hab =>
      obtain ⟨p, hp, hpe⟩ := mem_map.1 hab
      rw [hψ, Prod.mk.injEq] at hpe
      exact ⟨p.1, p.2, hpe.1, hpe.2, Relation.TransGen.single hp⟩
    | tail _ hbc ih =>
      obtain ⟨a, c, ha, hc, hac⟩ := ih
      obtain ⟨p, hp, hpe⟩ := mem_map.1 hbc
      rw [hψ, Prod.mk.injEq] at hpe
      have : p.1 = c := hinj (hpe.1.trans hc.symm)
      subst this
      exact ⟨a, p.2, ha, hpe.2, hac.tail hp⟩
  apply card_nbij' (fun D => D.map ψ) (fun D' => (U ×ˢ U).filter (fun p => ψ p ∈ D'))
  · intro D hD
    simp only [mem_coe] at hD ⊢
    obtain ⟨⟨o1, o2, o3⟩, hac⟩ := (mem_AOs G).1 hD
    refine (mem_AOs G').2 ⟨⟨fun p hp => ?_, fun u hu v hv huv => ?_, fun u v h1 h2 => ?_⟩, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
      obtain ⟨a, b, c⟩ := o1 q hq
      exact ⟨mem_map_of_mem _ a, mem_map_of_mem _ b, (hadj _ _).1 c⟩
    · obtain ⟨u', hu', rfl⟩ := mem_map.1 hu
      obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
      rcases o2 u' hu' v' hv' ((hadj _ _).2 huv) with h | h
      · left; exact mem_map.2 ⟨_, h, rfl⟩
      · right; exact mem_map.2 ⟨_, h, rfl⟩
    · obtain ⟨p, hp, hpe⟩ := mem_map.1 h1
      obtain ⟨q, hq, hqe⟩ := mem_map.1 h2
      rw [hψ, Prod.mk.injEq] at hpe hqe
      have e1 : q.1 = p.2 := hinj (hqe.1.trans hpe.2.symm)
      have e2 : q.2 = p.1 := hinj (hqe.2.trans hpe.1.symm)
      apply o3 p.1 p.2 hp
      rw [← e1, ← e2]; exact hq
    · intro x hx
      obtain ⟨a, b, ha, hb, hab⟩ := tg2 D x x hx
      have : a = b := hinj (ha.trans hb.symm)
      subst this
      exact hac a hab
  · intro D' hD'
    simp only [mem_coe] at hD' ⊢
    obtain ⟨⟨o1, o2, o3⟩, hac⟩ := (mem_AOs G').1 hD'
    refine (mem_AOs G).2 ⟨⟨fun p hp => ?_, fun u hu v hv huv => ?_, fun u v h1 h2 => ?_⟩, ?_⟩
    · rw [mem_filter, mem_product] at hp
      obtain ⟨-, -, c⟩ := o1 _ hp.2
      exact ⟨hp.1.1, hp.1.2, (hadj _ _).2 c⟩
    · rcases o2 (φ u) (mem_map_of_mem _ hu) (φ v) (mem_map_of_mem _ hv) ((hadj _ _).1 huv) with h | h
      · left; exact mem_filter.2 ⟨mem_product.2 ⟨hu, hv⟩, h⟩
      · right; exact mem_filter.2 ⟨mem_product.2 ⟨hv, hu⟩, h⟩
    · exact o3 _ _ (mem_filter.1 h1).2 (mem_filter.1 h2).2
    · intro v hv
      exact hac (φ v) (Relation.TransGen.lift
        (r := fun a b => (a, b) ∈ (U ×ˢ U).filter (fun p => ψ p ∈ D'))
        (p := fun x y => (x, y) ∈ D') φ (fun a b hab => (mem_filter.1 hab).2) v v hv)
  · intro D hD
    simp only [mem_coe] at hD
    obtain ⟨⟨o1, -, -⟩, -⟩ := (mem_AOs G).1 hD
    ext p
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨q, hq, hqe⟩ := mem_map.1 h
      rw [ψ.injective hqe] at hq
      exact hq
    · intro h
      obtain ⟨a, b, -⟩ := o1 p h
      exact ⟨⟨a, b⟩, mem_map_of_mem _ h⟩
  · intro D' hD'
    simp only [mem_coe] at hD'
    obtain ⟨⟨o1, -, -⟩, -⟩ := (mem_AOs G').1 hD'
    ext p
    simp only [mem_map, mem_filter, mem_product]
    constructor
    · rintro ⟨q, ⟨-, h⟩, rfl⟩; exact h
    · intro h
      obtain ⟨a, b, -⟩ := o1 p h
      obtain ⟨a', ha', ea⟩ := mem_map.1 a
      obtain ⟨b', hb', eb⟩ := mem_map.1 b
      refine ⟨(a', b'), ⟨⟨ha', hb'⟩, ?_⟩, ?_⟩
      · rw [hψ, ea, eb]; exact h
      · rw [hψ, ea, eb]

end General

/-! ## 2. The complement of the path on ℕ -/

/-- Complement of the infinite path: i ~ j iff |i - j| ≥ 2. -/
def Hn : SimpleGraph ℕ where
  Adj a b := a + 2 ≤ b ∨ b + 2 ≤ a
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by omega⟩

theorem Hn_adj (a b : ℕ) : Hn.Adj a b ↔ a + 2 ≤ b ∨ b + 2 ≤ a := Iff.rfl

/-- The nonempty independent sets of Hn[U]: singletons and consecutive pairs. -/
theorem indep_eq (U : Finset ℕ) :
    U.powerset.filter (fun S => S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ Hn.Adj a b) =
      U.image (fun x => {x}) ∪ (U.filter (fun x => x + 1 ∈ U)).image (fun x => {x, x + 1}) := by
  ext S
  simp only [mem_filter, mem_powerset, mem_union, mem_image, Hn_adj]
  constructor
  · rintro ⟨hSU, hne, hind⟩
    set a := S.min' hne
    have ha : a ∈ S := S.min'_mem hne
    have hle : ∀ b ∈ S, a ≤ b ∧ b ≤ a + 1 := by
      intro b hb
      have h1 := S.min'_le b hb
      have h2 := hind a ha b hb
      omega
    by_cases h1 : a + 1 ∈ S
    · right
      refine ⟨a, ⟨hSU ha, hSU h1⟩, ?_⟩
      ext b
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> assumption
      · intro hb; have := hle b hb; omega
    · left
      refine ⟨a, hSU ha, ?_⟩
      ext b
      simp only [mem_singleton]
      constructor
      · rintro rfl; exact ha
      · intro hb
        have := hle b hb
        rcases (show b = a ∨ b = a + 1 by omega) with h | h
        · exact h
        · exact absurd (h ▸ hb) h1
  · rintro (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hx1⟩, rfl⟩)
    · refine ⟨singleton_subset_iff.2 hx, singleton_nonempty x, ?_⟩
      intro a ha b hb
      rw [mem_singleton] at ha hb
      omega
    · refine ⟨insert_subset hx (singleton_subset_iff.2 hx1), insert_nonempty _ _, ?_⟩
      intro a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      omega

/-- The recursion of `AO_rec` for Hn, written with singletons and pairs. -/
theorem AO_Hn_rec (U : Finset ℕ) (hU : U.Nonempty) :
    (AO Hn U : ℤ) = ∑ x ∈ U, (AO Hn (U.erase x) : ℤ) -
      ∑ x ∈ U.filter (fun x => x + 1 ∈ U), (AO Hn (U \ {x, x + 1}) : ℤ) := by
  rw [AO_rec Hn U hU, indep_eq, sum_union]
  · rw [sum_image (fun x _ y _ h => singleton_injective h),
      sum_image (fun x _ y _ h => by
        have := congrArg (fun s : Finset ℕ => x ∈ s) h
        simp only [mem_insert, mem_singleton, true_or, eq_iff_iff, true_iff] at this
        have := congrArg (fun s : Finset ℕ => y ∈ s) h
        simp only [mem_insert, mem_singleton, true_or, eq_iff_iff, iff_true] at this
        omega)]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · apply sum_congr rfl; intro x _
      rw [card_singleton, sdiff_singleton_eq_erase]; ring
    · apply sum_congr rfl; intro x _
      rw [card_pair (by omega)]; ring
  · rw [disjoint_left]
    intro S h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.1 h1
    obtain ⟨y, -, hy⟩ := mem_image.1 h2
    have := congrArg card hy
    rw [card_singleton, card_pair (by omega)] at this
    omega

/-! ## 3. The matching sum -/

/-- L (left endpoints) is a matching of the path on U. -/
def isM (U L : Finset ℕ) : Prop := L ⊆ U ∧ ∀ i ∈ L, i + 1 ∈ U ∧ i + 1 ∉ L

noncomputable def Ms (U : Finset ℕ) : Finset (Finset ℕ) := U.powerset.filter (isM U)

noncomputable def fM (U : Finset ℕ) : ℤ :=
  ∑ L ∈ Ms U, (-1 : ℤ) ^ L.card * ((U.card - L.card).factorial : ℤ)

theorem mem_Ms {U L : Finset ℕ} : L ∈ Ms U ↔ isM U L := by
  unfold Ms; rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- x is not covered by the matching L. -/
def unc (L : Finset ℕ) (x : ℕ) : Prop := x ∉ L ∧ ∀ i ∈ L, i + 1 ≠ x

theorem card_unc (U L : Finset ℕ) (hL : isM U L) :
    (U.filter (unc L)).card + 2 * L.card = U.card := by
  have hdisj1 : Disjoint L (L.image (· + 1)) := by
    rw [disjoint_left]; intro a ha hb
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
    exact (hL.2 i hi).2 ha
  have hc : (L.image (· + 1)).card = L.card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hcov : L ∪ L.image (· + 1) ⊆ U := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · exact hL.1 h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h; exact (hL.2 i hi).1
  have hsplit : U.filter (unc L) = U \ (L ∪ L.image (· + 1)) := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_union, mem_image, unc, not_or, not_exists, not_and]
    all_goals tauto
  rw [hsplit, card_sdiff_of_subset hcov, card_union_of_disjoint hdisj1, hc]
  have := card_le_card hcov
  rw [card_union_of_disjoint hdisj1, hc] at this
  omega

theorem Ms_erase (U : Finset ℕ) (x : ℕ) : Ms (U.erase x) = (Ms U).filter (fun L => unc L x) := by
  ext L
  rw [mem_filter, mem_Ms, mem_Ms]
  simp only [isM, unc, mem_erase]
  constructor
  · rintro ⟨h1, h3⟩
    refine ⟨⟨fun i hi => (mem_erase.1 (h1 hi)).2, fun i hi => ⟨(h3 i hi).1.2, (h3 i hi).2⟩⟩,
      fun h => (mem_erase.1 (h1 h)).1 rfl, fun i hi => (h3 i hi).1.1⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨fun i hi => mem_erase.2 ⟨fun h => h2 (h ▸ hi), h1 hi⟩,
      fun i hi => ⟨⟨h4 i hi, (h3 i hi).1⟩, (h3 i hi).2⟩⟩

theorem fM_erase (U : Finset ℕ) (x : ℕ) (hx : x ∈ U) :
    fM (U.erase x) = ∑ L ∈ (Ms U).filter (fun L => unc L x),
      (-1 : ℤ) ^ L.card * ((U.card - 1 - L.card).factorial : ℤ) := by
  rw [fM, Ms_erase, card_erase_of_mem hx]

theorem fM_pair (U : Finset ℕ) (x : ℕ) (hx : x ∈ U) (hx1 : x + 1 ∈ U) :
    fM (U \ {x, x + 1}) = ∑ L ∈ (Ms U).filter (fun L => x ∈ L),
      -((-1 : ℤ) ^ L.card * ((U.card - 1 - L.card).factorial : ℤ)) := by
  have hcard : (U \ {x, x + 1}).card = U.card - 2 := by
    rw [card_sdiff_of_subset (insert_subset hx (singleton_subset_iff.2 hx1)), card_pair (by omega)]
  unfold fM
  rw [hcard]
  apply sum_nbij' (fun L => insert x L) (fun L => L.erase x)
  · intro L hL
    simp only [mem_coe, mem_Ms, isM, subset_sdiff, disjoint_insert_right, disjoint_singleton_right]
      at hL
    obtain ⟨⟨hLU, hxL, hx1L⟩, h2⟩ := hL
    simp only [mem_coe, mem_filter, mem_Ms, isM, mem_insert, true_or, and_true]
    refine ⟨insert_subset hx hLU, ?_⟩
    rintro i (rfl | hi)
    · exact ⟨hx1, by rintro (h | h) <;> first | omega | exact hx1L h⟩
    · obtain ⟨h3, h4⟩ := h2 i hi
      rw [mem_sdiff, mem_insert, mem_singleton, not_or] at h3
      exact ⟨h3.1, by rintro (h | h) <;> first | exact h3.2.1 h | exact h4 h⟩
  · intro L hL
    simp only [mem_coe, mem_filter, mem_Ms, isM] at hL
    obtain ⟨⟨hLU, h2⟩, hxL⟩ := hL
    simp only [mem_coe, mem_Ms, isM]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [mem_erase] at hi
      rw [mem_sdiff, mem_insert, mem_singleton, not_or]
      refine ⟨hLU hi.2, hi.1, fun h => ?_⟩
      have := (h2 x hxL).2
      rw [← h] at this
      exact this hi.2
    · intro i hi
      rw [mem_erase] at hi
      obtain ⟨h3, h4⟩ := h2 i hi.2
      refine ⟨?_, fun h => h4 (mem_of_mem_erase h)⟩
      rw [mem_sdiff, mem_insert, mem_singleton, not_or]
      refine ⟨h3, fun h => h4 (h ▸ hxL), fun h => ?_⟩
      have : i = x := by omega
      exact hi.1 this
  · intro L hL
    simp only [mem_coe, mem_Ms, isM, subset_sdiff, disjoint_insert_right] at hL
    exact erase_insert hL.1.2.1
  · intro L hL
    simp only [mem_coe, mem_filter] at hL
    exact insert_erase hL.2
  · intro L hL
    simp only [mem_coe, mem_Ms, isM, subset_sdiff, disjoint_insert_right] at hL
    rw [card_insert_of_notMem hL.1.2.1, pow_succ]
    have : U.card - 2 - L.card = U.card - 1 - (L.card + 1) := by omega
    rw [this]; ring

theorem two_card_le (U L : Finset ℕ) (hL : isM U L) : 2 * L.card ≤ U.card := by
  have := card_unc U L hL; omega

/-- The first-block recursion for the matching sum. -/
theorem fM_rec (U : Finset ℕ) (hU : U.Nonempty) :
    fM U = ∑ x ∈ U, fM (U.erase x) - ∑ x ∈ U.filter (fun x => x + 1 ∈ U), fM (U \ {x, x + 1}) := by
  rw [sum_congr rfl (fun x hx => fM_erase U x hx),
    sum_congr rfl (fun x hx => fM_pair U x (mem_filter.1 hx).1 (mem_filter.1 hx).2)]
  rw [sum_comm' (t' := Ms U) (s' := fun L => U.filter (unc L)) (by
      intro x L
      simp only [mem_filter]
      tauto)]
  rw [sum_comm' (t' := Ms U) (s' := fun L => L) (by
      intro x L
      simp only [mem_filter]
      constructor
      · rintro ⟨-, h, hx⟩; exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩
        have hL := mem_Ms.1 h
        exact ⟨⟨hL.1 hx, (hL.2 x hx).1⟩, h, hx⟩)]
  simp only [sum_const, smul_neg, nsmul_eq_mul]
  rw [fM, sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro L hL
  have hc := card_unc U L (mem_Ms.1 hL)
  have h2 := two_card_le U L (mem_Ms.1 hL)
  have hpos : 1 ≤ U.card - L.card := by have := card_pos.2 hU; omega
  obtain ⟨b, hb⟩ : ∃ b, U.card - L.card = b + 1 := ⟨U.card - L.card - 1, by omega⟩
  have hb' : U.card - 1 - L.card = b := by omega
  rw [hb, hb', Nat.factorial_succ]
  have hu : ((U.filter (unc L)).card : ℤ) = (b + 1 : ℤ) - L.card := by
    have : (U.filter (unc L)).card + L.card = b + 1 := by omega
    have : ((U.filter (unc L)).card : ℤ) + L.card = b + 1 := by exact_mod_cast this
    linarith
  rw [hu]
  push_cast
  ring

/-- AO = matching sum on every finite U ⊆ ℕ. -/
theorem AO_Hn (U : Finset ℕ) : (AO Hn U : ℤ) = fM U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have hA : AOs Hn ∅ = {∅} := by
      ext D
      rw [mem_AOs, mem_singleton]
      constructor
      · rintro ⟨⟨h1, -, -⟩, -⟩
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        exact absurd (h1 p hp).1 (notMem_empty _)
      · rintro rfl
        refine ⟨⟨fun p hp => absurd hp (notMem_empty _), fun u hu => absurd hu (notMem_empty _),
          fun u v h => absurd h (notMem_empty _)⟩, fun v hv => ?_⟩
        obtain ⟨c, -, h⟩ := Relation.TransGen.tail'_iff.1 hv
        exact absurd h (notMem_empty _)
    have hM : Ms ∅ = {∅} := by
      ext L
      rw [mem_Ms, mem_singleton, isM, subset_empty]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun i hi => absurd hi (notMem_empty _)⟩
    rw [AO, hA, fM, hM]; simp
  · rw [AO_Hn_rec U hU, fM_rec U hU]
    congr 1
    · apply sum_congr rfl; intro x hx
      exact ih _ (erase_ssubset hx)
    · apply sum_congr rfl; intro x hx
      exact ih _ (sdiff_ssubset (insert_subset (mem_filter.1 hx).1
        (singleton_subset_iff.2 (mem_filter.1 hx).2)) (insert_nonempty _ _))

/-! ## 4. Matchings of the path on {0, ..., m-1} -/

noncomputable def numM (m k : ℕ) : ℕ := ((Ms (range m)).filter (fun L => L.card = k)).card

theorem Ms_succ_succ (m : ℕ) :
    Ms (range (m + 2)) = Ms (range (m + 1)) ∪ (Ms (range m)).image (insert m) := by
  ext L
  simp only [mem_union, mem_image, mem_Ms, isM, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hm : m ∈ L
    · right
      refine ⟨L.erase m, ⟨fun i hi => ?_, fun i hi => ?_⟩, insert_erase hm⟩
      · rw [mem_erase] at hi
        have := h2 i hi.2
        rw [mem_range]
        by_contra hc
        have : i + 1 = m := by have := (h2 i hi.2).1; omega
        exact (h2 i hi.2).2 (this ▸ hm)
      · rw [mem_erase] at hi
        obtain ⟨h3, h4⟩ := h2 i hi.2
        refine ⟨?_, fun h => h4 (mem_of_mem_erase h)⟩
        by_contra hc
        have : i + 1 = m := by have := h1 hi.2; rw [mem_range] at this; omega
        exact h4 (this ▸ hm)
    · left
      refine ⟨fun i hi => ?_, fun i hi => ⟨?_, (h2 i hi).2⟩⟩
      · have := (h2 i hi).1
        rw [mem_range]
        have : i ≠ m := fun h => hm (h ▸ hi)
        omega
      · have := (h2 i hi).1
        have : i ≠ m := fun h => hm (h ▸ hi)
        omega
  · rintro (⟨h1, h2⟩ | ⟨L', ⟨h1, h2⟩, rfl⟩)
    · refine ⟨fun i hi => ?_, fun i hi => ⟨?_, (h2 i hi).2⟩⟩
      · have := h1 hi; rw [mem_range] at this ⊢; omega
      · have := (h2 i hi).1; omega
    · have hmL : m ∉ L' := fun h => by have := h1 h; rw [mem_range] at this; omega
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [mem_insert] at hi
        rcases hi with rfl | hi
        · rw [mem_range]; omega
        · have := h1 hi; rw [mem_range] at this ⊢; omega
      · rw [mem_insert] at hi
        rcases hi with rfl | hi
        · refine ⟨by omega, ?_⟩
          rw [mem_insert]
          rintro (h | h)
          · omega
          · have := h1 h; rw [mem_range] at this; omega
        · obtain ⟨h3, h4⟩ := h2 i hi
          refine ⟨by omega, ?_⟩
          rw [mem_insert]
          rintro (h | h)
          · omega
          · exact h4 h

theorem numM_zero_right (m : ℕ) : numM m 0 = 1 := by
  unfold numM
  rw [card_eq_one]
  refine ⟨∅, ?_⟩
  ext L
  simp only [mem_filter, mem_singleton, card_eq_zero]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨mem_Ms.2 ⟨empty_subset _, fun i hi => absurd hi (notMem_empty _)⟩, rfl⟩

theorem Ms_small (m : ℕ) (hm : m ≤ 1) : Ms (range m) = {∅} := by
  ext L
  simp only [mem_Ms, isM, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    have := (h2 i hi).1
    have := h1 hi
    rw [mem_range] at *
    omega
  · rintro rfl; exact ⟨empty_subset _, fun i hi => absurd hi (notMem_empty _)⟩

theorem numM_eq (m k : ℕ) : numM m k = (m - k).choose k := by
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
  rcases k with _ | k
  · rw [numM_zero_right]; simp
  rcases (show m ≤ 1 ∨ 2 ≤ m by omega) with hm | hm
  · unfold numM
    rw [Ms_small m hm]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hsplit : numM (m + 2) (k + 1) = numM (m + 1) (k + 1) + numM m k := by
    unfold numM
    rw [Ms_succ_succ, filter_union, card_union_of_disjoint]
    · congr 1
      rw [filter_image, card_image_of_injOn]
      · congr 1
        apply filter_congr
        intro L hL
        have hmL : m ∉ L := fun h => by
          have := (mem_Ms.1 hL).1 h; rw [mem_range] at this; omega
        rw [card_insert_of_notMem hmL]
        omega
      · intro A hA B hB h
        simp only [coe_filter, Set.mem_setOf_eq] at hA hB
        have hmA : m ∉ A := fun hh => by
          have := (mem_Ms.1 hA.1).1 hh; rw [mem_range] at this; omega
        have hmB : m ∉ B := fun hh => by
          have := (mem_Ms.1 hB.1).1 hh; rw [mem_range] at this; omega
        rw [← erase_insert hmA, ← erase_insert hmB]
        rw [h]
    · rw [disjoint_left]
      intro L h1 h2
      rw [mem_filter, mem_image] at h2
      obtain ⟨⟨L', -, rfl⟩, -⟩ := h2
      have := ((mem_Ms.1 (mem_filter.1 h1).1).2 m (mem_insert_self m L')).1
      rw [mem_range] at this
      omega
  rw [hsplit, ih (m + 1) (by omega), ih m (by omega)]
  by_cases hk : k ≤ m
  · rw [show m + 2 - (k + 1) = (m - k) + 1 by omega, show m + 1 - (k + 1) = m - k by omega,
      Nat.choose_succ_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega)]

theorem fM_range (m : ℕ) :
    fM (range m) = ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * ((m - k).choose k : ℤ) * ((m - k).factorial : ℤ) := by
  unfold fM
  rw [card_range]
  rw [← sum_fiberwise_of_maps_to (g := fun L : Finset ℕ => L.card) (t := range (m + 1)) (by
      intro L hL
      have := card_le_card (mem_Ms.1 hL).1
      rw [card_range] at this
      rw [mem_range]; omega)]
  apply sum_congr rfl
  intro k _
  rw [sum_congr rfl (fun L hL => by rw [(mem_filter.1 hL).2]), sum_const, nsmul_eq_mul]
  have : ((Ms (range m)).filter (fun L => L.card = k)).card = (m - k).choose k := numM_eq m k
  rw [this]
  ring

/-! ## 5. The entry -/

/-- A013999, in the form of E. Munarini's formula recorded in the entry:
a(n) = Σ_{k=0}^{⌊(n+1)/2⌋} C(n-k+1, k) (-1)^k (n-k+1)!. -/
def A013999 (n : ℕ) : ℤ :=
  ∑ k ∈ range ((n + 1) / 2 + 1), ((n - k + 1).choose k : ℤ) * (-1) ^ k * ((n - k + 1).factorial : ℤ)

theorem A013999_data : (List.range 10).map A013999 = [1, 1, 2, 8, 42, 258, 1824, 14664, 132360, 1326120] := by
  decide

theorem pathGraph_compl_adj (m : ℕ) (a b : Fin m) :
    ((SimpleGraph.pathGraph m)ᶜ).Adj a b ↔ Hn.Adj (Fin.valEmbedding a) (Fin.valEmbedding b) := by
  rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj, Hn_adj]
  simp only [Fin.valEmbedding_apply, ne_eq, Fin.ext_iff]
  omega

/-- The number of acyclic orientations of the complement of the path on m vertices. -/
theorem numAO_pathCompl (m : ℕ) :
    (numAcyclicOrientations ((SimpleGraph.pathGraph m)ᶜ) : ℤ) =
      ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * ((m - k).choose k : ℤ) * ((m - k).factorial : ℤ) := by
  unfold numAcyclicOrientations
  rw [AO_map _ Hn Fin.valEmbedding (pathGraph_compl_adj m), Fin.map_valEmbedding_univ,
    Nat.Iio_eq_range, AO_Hn, fM_range]

/-- **OEIS A013999** (conjecture of M. Rubey): A013999(n) is the number of acyclic orientations
of the complement of the path graph on n + 1 vertices. -/
theorem oeis_A013999 (n : ℕ) :
    (numAcyclicOrientations ((SimpleGraph.pathGraph (n + 1))ᶜ) : ℤ) = A013999 n := by
  rw [numAO_pathCompl, A013999]
  rw [← sum_subset (s₁ := range ((n + 1) / 2 + 1)) (s₂ := range (n + 1 + 1))
    (fun k hk => by rw [mem_range] at hk ⊢; omega) (fun k hk hk' => by
      rw [mem_range] at hk hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp)]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [show n + 1 - k = n - k + 1 by omega]
  ring

end A013999

#print axioms A013999.AO_rec
#print axioms A013999.AO_Hn
#print axioms A013999.oeis_A013999
