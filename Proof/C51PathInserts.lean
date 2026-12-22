module
import all EvenOrderedSeparator
import all Erdos556External.LayerRoutes
import all C51RetainedSplice
import all Erdos556.IndexedPaths

/-! Insert ranked separator vertices in a path while keeping its two
endpoints and keeping every vertex on the indicated support. -/
namespace Erdos556External.C51PathInserts

open Erdos556 OddWindows RamseyC9 Finset EvenSeparatorInsertion LayerRoutes

set_option autoImplicit false

private theorem edge_with_two_contacts {n k : Nat} (G : Graph n) (U : Finset (Fin n))
    {a b : Fin n} (R : Route G.Adj U.toList k a b) (v : Fin n)
    (enough : 2*(missed G U v).card<k) :
    ∃ i : Fin k, G.Adj v (R.path.vertex i.castSucc) ∧ G.Adj v (R.path.vertex i.succ) := by
  classical
  let bad : Finset (Fin (k+1)) := univ.filter (fun i => ¬G.Adj v (R.path.vertex i))
  let left : Finset (Fin k) := univ.filter (fun i => i.castSucc∈bad)
  let right : Finset (Fin k) := univ.filter (fun i => i.succ∈bad)
  let leftMap : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  let rightMap : Fin k ↪ Fin (k+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  have badCap : bad.card≤(missed G U v).card := by
    let embed : Fin (k+1) ↪ Fin n := ⟨R.path.vertex,R.path.injective⟩
    rw [←card_map embed]
    apply card_le_card
    intro w hw
    obtain ⟨i,inside,rfl⟩ := mem_map.mp hw
    exact missed_iff.mpr ⟨mem_toList.mp (R.inside i),(mem_filter.mp inside).2⟩
  have leftCap : left.card≤bad.card := by
    rw [←card_map leftMap]
    apply card_le_card
    intro i hi
    obtain ⟨j,inside,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp inside).2
  have rightCap : right.card≤bad.card := by
    rw [←card_map rightMap]
    apply card_le_card
    intro i hi
    obtain ⟨j,inside,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp inside).2
  by_contra! absent
  have cover : univ ⊆ left∪right := by
    intro i _
    by_cases first : G.Adj v (R.path.vertex i.castSucc)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,absent i first⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,first⟩⟩)
  have total := card_le_card cover
  simp only [card_univ,Fintype.card_fin] at total
  have union := card_union_le left right
  omega

theorem insertOne {n k : Nat} (G : Graph n) (U : Finset (Fin n))
    {a b : Fin n} (R : Route G.Adj U.toList k a b) (v : Fin n) (outside : v∉U)
    (enough : 2*(missed G U v).card<k) :
    Nonempty (Route G.Adj (insert v U).toList (k+1) a b) := by
  classical
  obtain ⟨i,left,right⟩ := edge_with_two_contacts G U R v enough
  let x := R.path.vertex i.castSucc
  let y := R.path.vertex i.succ
  have fresh (j : Fin (k+1)) : R.path.vertex j≠v := fun eq =>
    outside (eq ▸ mem_toList.mp (R.inside j))
  have xy : x≠y := fun eq => by
    have indices := congrArg Fin.val (R.path.injective eq)
    change i.val=i.val+1 at indices
    omega
  let simple : Erdos556Splices.Simple G.Adj [x,v,y] :=
    ⟨by simp [show x≠v from fresh i.castSucc,xy,show v≠y from (fresh i.succ).symm],
      .cons (G.symmetric left) (.cons right (.single y))⟩
  let P : Path G.Adj (2+1) := IndexedPaths.ofList [x,v,y] simple (rfl : [x,v,y].length=2+1)
  obtain ⟨Q,first,last,stays⟩ := C51RetainedSplice.replace_segment R.path P
    (by decide) i.castSucc i.succ (by simp) (by rfl) (by rfl)
    (fun z lo hi j _ => by
      change z.val<2 at hi
      have middle : z=(1 : Fin 3) := Fin.ext (by change z.val=1; omega)
      subst z
      exact fresh j)
  have size : k-i.succ.val+i.castSucc.val+2=k+1 := by
    have bound := i.isLt
    change k-(i.val+1)+i.val+2=k+1
    omega
  have starts := first.trans R.starts
  have ends := last.trans R.ends
  have contained (j : Fin (k-i.succ.val+i.castSucc.val+2+1)) :
      Q.vertex j∈(insert v U).toList := by
    apply mem_toList.mpr
    rcases stays j with ⟨z,_,eq⟩ | ⟨z,lo,hi,eq⟩
    · exact eq.symm ▸ mem_insert_of_mem (mem_toList.mp (R.inside z))
    · change z.val<2 at hi
      have middle : z=(1 : Fin 3) := Fin.ext (by change z.val=1; omega)
      subst z
      exact eq.symm ▸ mem_insert_self v U
  let extended : Route G.Adj (insert v U).toList (k-i.succ.val+i.castSucc.val+2) a b :=
    ⟨Q,starts,ends,contained⟩
  exact ⟨size ▸ extended⟩

theorem insertRanked {n r : Nat} (G : Graph n) (A : Finset (Fin n)) {a b : Fin n}
    (R : Route G.Adj A.toList (A.card-1) a b) (_positive : 1≤A.card)
    (B : Fin r↪Fin n) (outside : ∀ i,B i∉A)
    (room : ∀ i,2*(missed G A (B i)).card+i.val<A.card-1) :
    Nonempty (Route G.Adj (A∪univ.map B).toList (A.card-1+r) a b) := by
  classical
  let P (q : Nat) := (univ.filter (fun i : Fin r=>i.val<q)).map B
  have member (q : Nat) (w : Fin n) : w∈P q ↔ ∃ i : Fin r,i.val<q ∧ B i=w := by
    simp [P,mem_map,mem_filter]
  have empty : P 0=∅ := by
    ext w
    simp [member]
  have new (q : Nat) (low : q<r) : B ⟨q,low⟩∉P q := by
    intro h
    obtain ⟨i,ineq,eq⟩ := (member _ _).mp h
    have same := congrArg Fin.val (B.injective eq)
    change i.val=q at same
    omega
  have extend (q : Nat) (low : q<r) : P (q+1)=insert (B ⟨q,low⟩) (P q) := by
    ext w
    rw [member,mem_insert,member]
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases listed : i.val<q
      · exact Or.inr ⟨i,listed,rfl⟩
      exact Or.inl (congrArg B (Fin.ext (show i.val=q by omega)))
    rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨⟨q,low⟩,Nat.lt_succ_self q,rfl⟩
    exact ⟨i,by omega,rfl⟩
  have walk : ∀ q, q≤r → (P q).card=q ∧
      Nonempty (Route G.Adj (A∪P q).toList (A.card-1+q) a b) := by
    intro q
    induction q with
    | zero =>
      intro _
      rw [empty]
      simpa using (show Nonempty (Route G.Adj A.toList (A.card-1) a b) from ⟨R⟩)
    | succ q ih =>
      intro fit
      have low : q<r := by omega
      have next := extend q low
      obtain ⟨size,⟨C⟩⟩ := ih (by omega)
      let t : Fin r := ⟨q,low⟩
      refine ⟨by rw [next,card_insert_of_notMem (new q low),size],?_⟩
      have fresh : B t∉A∪P q := fun h=>(mem_union.mp h).elim (outside t) (new q low)
      have enough : 2*(missed G (A∪P q) (B t)).card<A.card-1+q := by
        have bound := missed_union_le G A (P q) (B t)
        have permitted := room t
        change 2*(missed G A (B t)).card+q<A.card-1 at permitted
        omega
      obtain ⟨nextRoute⟩ := insertOne G (A∪P q) C (B t) fresh enough
      have support : insert (B t) (A∪P q)=A∪P (q+1) := by
        rw [next]
        ext w
        simp [t,or_left_comm]
      rw [support,Nat.add_assoc] at nextRoute
      exact ⟨nextRoute⟩
  have full : P r=univ.map B := by
    ext w
    rw [member,mem_map]
    simp
  simpa only [full] using (walk r (le_refl _)).2

#print axioms insertOne
#print axioms insertRanked
end Erdos556External.C51PathInserts
