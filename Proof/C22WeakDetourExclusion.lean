module
import all C22WeakDetourTransport

namespace Erdos556External.C22WeakDetourExclusion
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open C32WeakDetourData (Core)
open C22WeakDetourData C22WeakDetourTransport
open scoped Classical
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 16≤δ) (credit : 20≤δ+surplus) (heavy : 38≤2*δ+surplus)
    (orderLarge : 32≤Fintype.card V) (long : 16≤p) (roof : p≤19) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (B C : Finset (Core q)) (toB : ∀ i, i∈B ↔ G.Adj (Q.vertex i) b.val.val)
    (toC : ∀ i, i∈C ↔ G.Adj (Q.vertex i) c.val.val) (result : Certificate B C) : False := by
  classical
  let Z := Exterior P Q apart
  have enough : 3≤Fintype.card Z := by
    have sum := split_order G P Q apart
    change Fintype.card V=p+q+2+Fintype.card Z at sum
    omega
  obtain ⟨aux,auxB,auxC⟩ : ∃ z : Z,z≠b ∧ z≠c := by
    by_contra! absent
    have included : (Finset.univ : Finset Z) ⊆ {b,c} := by
      intro z _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_contra! no
      exact no.2 (absent z no.1)
    have size := Finset.card_le_card included
    rw [Finset.card_univ] at size
    have cardPair : ({b,c} : Finset Z).card=2 := by simp [different]
    omega
  let run (z : Z) (zb : z≠b) (zc : z≠c) (a s : Option (Core q))
      (atAnchor : ∀ i,some i=a → G.Adj (Q.vertex i) z.val.val)
      (atStar : ∀ i j,i≠j → some i=s → G.Adj (Q.vertex i) (Q.vertex j)) :
      PaidOrDirect ⟨B,C,a,s⟩ → False :=
    excludeUsing G minimum margin stock credit heavy long roof P Q apart standard detour b c z
      different zb zc ⟨B,C,a,s⟩ toB toC atAnchor atStar
  have noStar (i j : Core q) (_ : i≠j) (h : some i=none) : G.Adj (Q.vertex i) (Q.vertex j) := by
    cases h
  have noAnchor (i : Core q) (h : some i=none) : G.Adj (Q.vertex i) aux.val.val := by
    cases h
  have recruit (i : Core q) (awayB : i∉B) (awayC : i∉C) :=
    anchor_or_star G minimum stock roof small P Q apart standard b c i
      (fun edge=>awayB ((toB i).mpr edge)) (fun edge=>awayC ((toC i).mpr edge))
  have useStar {a : Core q} (adjacent : ∀ j : Core q,a≠j → G.Adj (Q.vertex a) (Q.vertex j))
      (i j : Core q) (ne : i≠j) (h : some i=some a) : G.Adj (Q.vertex i) (Q.vertex j) := by
    have equal := Option.some.inj h
    subst i
    exact adjacent j ne
  have useAnchor {a : Core q} {z : Z} (adjacent : G.Adj (Q.vertex a) z.val.val)
      (i : Core q) (h : some i=some a) : G.Adj (Q.vertex i) z.val.val := by
    have equal := Option.some.inj h
    subst i
    exact adjacent
  rcases result with direct|⟨a,⟨notB,notC,plan⟩,rest⟩
  · exact run aux auxB auxC none none noAnchor noStar (Or.inl direct)
  rcases recruit a notB notC with ⟨z,zb,zc,za⟩|⟨six,star⟩
  · exact run z zb zc (some a) none (useAnchor za) noStar plan
  rcases rest with small'|direct|⟨a',⟨notB',notC',plan'⟩,last⟩
  · omega
  · exact run aux auxB auxC none (some a) noAnchor (useStar star) (Or.inl direct)
  rcases recruit a' notB' notC' with ⟨z,zb,zc,za⟩|⟨_,star'⟩
  · exact run z zb zc (some a') (some a) (useAnchor za) (useStar star) plan'
  exact run aux auxB auxC none (some a') noAnchor (useStar star') (Or.inl last)

#print axioms exclude
end Erdos556External.C22WeakDetourExclusion
