module
public meta import Lean.PrivateName
import all C5NeighbourhoodEdges

/-! A vertex outside a five-vertex set with at least seven edges
cannot have three contacts to the set in a pentagon-free graph. -/
namespace Erdos556External.C5FiveShoreContactCap

open RamseyC12 C12ShortCircumference C5NeighbourhoodEdges
set_option autoImplicit false
set_option maxRecDepth 16384

macro "fiveShoreCycle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

private def weight (a b c d e f g h i j : Bool) : Nat :=
  (if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)+(if d then 1 else 0)+
  (if e then 1 else 0)+(if f then 1 else 0)+(if g then 1 else 0)+(if h then 1 else 0)+
  (if i then 1 else 0)+(if j then 1 else 0)

-- Each term lists the three edges of one path, with both ends among
-- the first three vertices in the shore. The external vertex closes it.
private def covered (a b c d e f g h i j : Bool) : Bool :=
  (a && f && h) || (b && i && g) || (c && f && e) ||
  (d && j && h) || (a && i && d) || (a && h && c) || (b && g && d)

private theorem checked : ∀ a b c d e f g h i j : Bool,
    weight a b c d e f g h i j≥7 → covered a b c d e f g h i j=true := by
  decide +kernel

theorem cap {n : Nat} (G : Graph n) (avoid : ¬ G.ContainsCycle 5)
    (Z : Finset (Fin n)) (five : Z.card=5) (dense : 7≤G.edgeCountIn Z.toList)
    (x : Fin n) (outside : x∉Z) :
    (Z.filter (fun a=>G.adj x a=true)).card≤2 := by
  classical
  let H := relation G
  let T := Z.filter (fun a=>G.adj x a=true)
  change T.card≤2
  by_contra! many
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  obtain ⟨c,hc,cb⟩ := Finset.exists_mem_ne
    (by rw [Finset.card_erase_of_mem ha];omega : 1<(T.erase a).card) b
  have cA := (Finset.mem_erase.mp hc).1
  have cT := (Finset.mem_erase.mp hc).2
  have aZ := (Finset.mem_filter.mp ha).1
  have bZ := (Finset.mem_filter.mp hb).1
  have cZ := (Finset.mem_filter.mp cT).1
  have xa : H.Adj x a := (Finset.mem_filter.mp ha).2
  have xb : H.Adj x b := (Finset.mem_filter.mp hb).2
  have xc : H.Adj x c := (Finset.mem_filter.mp cT).2
  let A : Finset (Fin n) := {a,b,c}
  let R := Z \ A
  have aSize : A.card=3 := by simp [A,ab,cA.symm,cb.symm]
  have aIn : A⊆Z := by simp [A,Finset.insert_subset_iff,aZ,bZ,cZ]
  have rSize : R.card=2 := by
    have rCount := Finset.card_sdiff_add_card_eq_card aIn
    change R.card+A.card=Z.card at rCount
    omega
  obtain ⟨d,hd,e,he,de⟩ := Finset.one_lt_card.mp (by omega : 1<R.card)
  have dZ := (Finset.mem_sdiff.mp hd).1
  have eZ := (Finset.mem_sdiff.mp he).1
  have da : d≠a := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : a∈A))
  have db : d≠b := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : b∈A))
  have dc : d≠c := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : c∈A))
  have ea : e≠a := fun eq=>(Finset.mem_sdiff.mp he).2 (eq.symm ▸ (by simp [A] : a∈A))
  have eb : e≠b := fun eq=>(Finset.mem_sdiff.mp he).2 (eq.symm ▸ (by simp [A] : b∈A))
  have ec : e≠c := fun eq=>(Finset.mem_sdiff.mp he).2 (eq.symm ▸ (by simp [A] : c∈A))
  have xa' : x≠a := fun eq=>outside (eq.symm ▸ aZ)
  have xb' : x≠b := fun eq=>outside (eq.symm ▸ bZ)
  have xc' : x≠c := fun eq=>outside (eq.symm ▸ cZ)
  have xd' : x≠d := fun eq=>outside (eq.symm ▸ dZ)
  have xe' : x≠e := fun eq=>outside (eq.symm ▸ eZ)
  let S : Finset (Fin n) := {a,b,c,d,e}
  have sIn : S⊆Z := by simp [S,Finset.insert_subset_iff,aZ,bZ,cZ,dZ,eZ]
  have sSize : S.card=5 := by
    simp [S,ab,cA.symm,da.symm,ea.symm,cb.symm,db.symm,eb.symm,dc.symm,ec.symm,de]
  have sEq : S=Z := Finset.eq_of_subset_of_card_le sIn (by omega)
  have once : [a,b,c,d,e].Nodup := by
    simp [ab,cA.symm,da.symm,ea.symm,cb.symm,db.symm,eb.symm,dc.symm,ec.symm,de]
  have order : Z.toList.Perm [a,b,c,d,e] := by
    apply (List.perm_ext_iff_of_nodup Z.nodup_toList once).mpr
    intro y
    rw [←sEq]
    simp [S]
  rw [G.edgeCountIn_perm order] at dense
  have enough : 7≤weight (G.adj a b) (G.adj a c) (G.adj a d) (G.adj a e)
      (G.adj b c) (G.adj b d) (G.adj b e) (G.adj c d) (G.adj c e) (G.adj d e) := by
    simpa [Graph.edgeCountIn,Graph.degreeIn,List.countP_cons,weight,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using dense
  have result := checked _ _ _ _ _ _ _ _ _ _ enough
  unfold covered at result
  simp only [Bool.and_eq_true, Bool.or_eq_true] at result
  have make {p q r s : Fin n} (pq : H.Adj p q) (qr : H.Adj q r) (rs : H.Adj r s)
      (xp : H.Adj x p) (xs : H.Adj x s) (pr : p≠r) (ps : p≠s)
      (qs : q≠s) (qx : q≠x) (rx : r≠x) : False := by
    exact avoid ((fiveShoreCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
      G p q r s x pq qr rs (H.symmetric xs) xp pr ps qs qx rx)
  rcases result with result|last
  · rcases result with result|sixth
    · rcases result with result|fifth
      · rcases result with result|fourth
        · rcases result with result|third
          · rcases result with first|second
            · exact make first.1.1 first.1.2 (H.symmetric first.2)
                xa xc da.symm cA.symm cb.symm xb'.symm xd'.symm
            exact make second.1.1 second.1.2 (H.symmetric second.2)
              xa xb ea.symm ab cb xc'.symm xe'.symm
          exact make third.1.1 (H.symmetric third.1.2) third.2
            xa xc ab cA.symm dc xd'.symm xb'.symm
        exact make fourth.1.1 (H.symmetric fourth.1.2) (H.symmetric fourth.2)
          xa xc da.symm cA.symm ec xe'.symm xd'.symm
      exact make (H.symmetric fifth.1.1) fifth.2 (H.symmetric fifth.1.2)
        xb xc eb.symm cb.symm cA.symm xa'.symm xe'.symm
    exact make (H.symmetric sixth.1.1) sixth.2 (H.symmetric sixth.1.2)
      xb xc db.symm cb.symm cA.symm xa'.symm xd'.symm
  exact make (H.symmetric last.1.1) last.2 (H.symmetric last.1.2)
    xc xb ec.symm cb ab xa'.symm xe'.symm

#print axioms cap
end Erdos556External.C5FiveShoreContactCap
