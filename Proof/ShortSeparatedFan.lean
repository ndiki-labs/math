module
import all ShortExteriorConnectivity

namespace Erdos556External.ShortSeparatedFan
open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
open ShortExteriorSplice (ExtendsBy)
universe u
set_option autoImplicit false

theorem on_geodesic {V : Type u} {G : SimpleGraph V} {a b : V} (W : G.Walk a b)
    (short : W.length=G.dist a b) (i : Nat) (room : i≤W.length) :
    G.dist a (W.getVert i)=i := by
  have first := G.dist_le (W.take i)
  have last := G.dist_le (W.drop i)
  rw [Walk.take_length, Nat.min_eq_left room] at first
  rw [Walk.drop_length] at last
  have total := ShortOutsidePacking.triangle (W.take i).reachable (W.drop i).reachable
  omega

theorem expanded_packing {V : Type u} [Fintype V] (G : SimpleGraph V)
    (connected : G.Preconnected) {D : Nat} (minimum : ∀ v,D≤degree G.Adj v)
    (F : V→Prop) (large : 2≤Nat.card {v // F v})
    (separated : ∀ x y,F x → F y → x≠y → 9≤G.dist x y) :
    (Nat.card {v // F v}+2)*(D+1)≤Fintype.card V := by
  classical
  let A := {v // F v}
  have pair : ∃ a b : A,a≠b := by
    by_contra! collapsed
    have limit := Fintype.card_le_of_injective (fun _ : A=>()) (fun _ _ _=>collapsed _ _)
    rw [show Fintype.card Unit=1 by decide] at limit
    change 2≤Nat.card A at large
    rw [Nat.card_eq_fintype_card] at large
    omega
  let possible (n : Nat) := ∃ a b : A,a≠b ∧ G.dist a.val b.val=n
  have candidate : ∃ n,possible n := by
    obtain ⟨a,b,ne⟩ := pair
    exact ⟨_,a,b,ne,rfl⟩
  let sep := Nat.find candidate
  obtain ⟨a,b,ne,same⟩ := Nat.find_spec candidate
  change G.dist a.val b.val=sep at same
  have minimumDist (x y : A) (ne : x≠y) : sep≤G.dist x.val y.val :=
    Nat.find_min' candidate ⟨x,y,ne,rfl⟩
  have wide : 9≤G.dist a.val b.val := separated _ _ a.property b.property
    (fun eq=>ne (Subtype.ext eq))
  obtain ⟨W,geodesic⟩ := (connected a.val b.val).exists_walk_length_eq_dist
  let z3 := W.getVert 3
  let z6 := W.getVert 6
  have first3 : G.dist a.val z3=3 := on_geodesic W geodesic 3 (by omega)
  have first6 : G.dist a.val z6=6 := on_geodesic W geodesic 6 (by omega)
  have between : 3≤G.dist z3 z6 := by
    have result := ShortOutsidePacking.triangle (connected a.val z3) (connected z3 z6)
    omega
  have avoid (z : V) (first : 3≤G.dist a.val z) (last : G.dist a.val z≤6)
      (v : A) : 3≤G.dist z v.val := by
    by_cases atA : v=a
    · rw [atA,SimpleGraph.dist_comm]
      exact first
    have near := minimumDist a v (fun h=>atA h.symm)
    have total := ShortOutsidePacking.triangle (connected a.val z) (connected z v.val)
    omega
  let extra (i : Fin 2) : V := if i=0 then z3 else z6
  have avoidExtra (i : Fin 2) (v : A) : 3≤G.dist (extra i) v.val := by
    fin_cases i
    · exact avoid z3 (by omega) (by omega) v
    exact avoid z6 (by omega) (by omega) v
  let center : Fin 2 ⊕ A → V := Sum.elim extra Subtype.val
  have far : ∀ i j,i≠j → 3≤G.dist (center i) (center j) := by
    rintro (i|i) (j|j) diff
    · have distinct : i≠j := fun h=>diff (congrArg Sum.inl h)
      fin_cases i <;> fin_cases j <;> first
      | exact (distinct rfl).elim
      | exact between
      | exact (SimpleGraph.dist_comm ▸ between)
    · exact avoidExtra i j
    · rw [SimpleGraph.dist_comm]
      exact avoidExtra j i
    have wide := separated i.val j.val i.property j.property
      (fun h=>diff (congrArg Sum.inr (Subtype.ext h)))
    exact (by decide : 3≤9).trans wide
  have bound := ShortOutsidePacking.separated G minimum center far
  rw [Fintype.card_sum,Fintype.card_fin,add_comm 2] at bound
  rw [Nat.card_eq_fintype_card]
  exact bound

theorem cap {V : Type u} [Fintype V] {p δ fan : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (absent : ¬ExtendsBy P 8) (fanPositive : 1≤fan)
    (budget : Nat.card (Outside P)<(fan+3)*(δ-(p+2)/2+1))
    (i j : Fin (p+1)) (gap : j.val=i.val+2) :
    Nat.card {x : Outside P // G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val}≤fan := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let F (x : Outside P) := G.Adj (P.vertex i) x.val ∧ G.Adj (P.vertex j) x.val
  have noExtends : ¬Extends P := by
    rintro ⟨d,positive,small,R,first,last⟩
    exact absent ⟨d,positive,by omega,R,first,last⟩
  have outsideMin (v : Outside P) : δ-(p+2)/2≤degree H.Adj v := by
    have count := BicycleLengthBound.contacts_sparse G P noExtends v.val v.property
    have total := degree_split P v.val
    have large := minimum v.val
    change δ-(p+2)/2≤outsideContacts P v.val
    omega
  have separated (x y : Outside P) (first : F x) (last : F y) (distinct : x≠y) :
      9≤H.dist x y := by
    by_contra! close
    obtain ⟨W,hW⟩ := (connected x y).exists_walk_length_eq_dist
    change W.length=H.dist x y at hW
    have positive : 0<W.length := by
      by_contra! zero
      exact distinct (W.eq_of_length_eq_zero (by omega))
    exact absent (ShortExteriorSplice.insert_between G P i j (by omega) W
      (by omega) (by omega) (W.isPath_of_length_eq_dist hW) first.1 last.2.symm)
  change Nat.card {x // F x}≤fan
  by_contra! huge
  have paid := expanded_packing H connected outsideMin F (by omega) separated
  have cost : fan+3≤Nat.card {x // F x}+2 := by omega
  have crossed := (Nat.mul_le_mul_right (δ-(p+2)/2+1) cost).trans paid
  rw [Nat.card_eq_fintype_card] at budget
  omega

#print axioms expanded_packing
#print axioms cap
end Erdos556External.ShortSeparatedFan
