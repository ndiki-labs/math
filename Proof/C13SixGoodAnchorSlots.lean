module
import all C13SixGoodCutContacts
import all C13CliqueSixOffContacts

/-! Christian Hissibini, private. In the real dense bipartite exterior,
an attachment to one clique vertex limits the return contacts of
every other retained vertex. Use the parity of the prescribed path
and the actual links at the two ends of the eleven-edge return. -/
namespace Erdos556External.C13SixGoodAnchorSlots

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixOffRows C13SixGoodCut C13SixGoodCutContacts
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private def sameSide {W : Finset (Fin n)} (C : Cut G W) (x y : Fin n) : Prop :=
  x∈kept G C.A C.B C.t ↔ y∈kept G C.A C.B C.t

private theorem prescribed {W : Finset (Fin n)} (C : Cut G W) {x y : Fin n}
    (hx : x∈good C) (hy : y∈good C) (ne : x≠y)
    {k : Nat} (lo : 2≤k) (hi : k≤11) (par : k%2=0 ↔ sameSide C x y) :
    Nonempty (On (relation G) k x y (↑W : Set (Fin n))) := by
  have left : 6≤(kept G C.A C.B C.t).card := (le_max_left _ _).trans C.leftRoom
  have right : 6≤(kept G C.B C.A C.s).card := (le_max_left _ _).trans C.rightRoom
  have lWidth : C.s+2≤(kept G C.A C.B C.t).card := (le_max_right _ _).trans C.leftRoom
  have rWidth : C.t+2≤(kept G C.B C.A C.s).card := (le_max_right _ _).trans C.rightRoom
  have alt : C.B∪C.A=W := (Finset.union_comm _ _).trans C.cover
  have exclusive {q : Fin n} (qq : q∈kept G C.B C.A C.s) : q∉kept G C.A C.B C.t :=
    fun inLeft=>Finset.disjoint_left.mp C.apart (Finset.mem_of_mem_filter _ inLeft) (Finset.mem_of_mem_filter _ qq)
  have positive : 0<k/2 := by omega
  rcases Finset.mem_union.mp hx with xA|xB <;> rcases Finset.mem_union.mp hy with yA|yB
  · have same : sameSide C x y := ⟨fun _=>yA,fun _=>xA⟩
    have parity := par.mpr same
    have eq : 2*(k/2)=k := by omega
    exact eq ▸ C.cover ▸ even G C.apart C.t positive (by omega) (by have := C.leftPair;omega) xA yA ne
  · have different : ¬sameSide C x y := fun h=>exclusive yB (h.mp xA)
    have parity : k%2=1 := by have never : k%2≠0 := fun q=>different (par.mp q);omega
    have eq : 2*(k/2)+1=k := by omega
    exact eq ▸ C.cover ▸ odd G C.apart C.t C.s positive (by omega)
      (by have := C.leftPair;omega) lWidth xA yB
  · have different : ¬sameSide C x y := fun h=>exclusive xB (h.mpr yA)
    have parity : k%2=1 := by have never : k%2≠0 := fun q=>different (par.mp q);omega
    have eq : 2*(k/2)+1=k := by omega
    exact eq ▸ alt ▸ odd G C.apart.symm C.s C.t positive (by omega)
      (by have := C.rightPair;omega) rWidth xB yA
  have same : sameSide C x y := ⟨fun h=>(exclusive xB h).elim,fun h=>(exclusive yB h).elim⟩
  have parity := par.mpr same
  have eq : 2*(k/2)=k := by omega
  exact eq ▸ alt ▸ even G C.apart.symm C.s positive (by omega) (by have := C.rightPair;omega) xB yB ne

private def zero (a : Fin 6) : On (relation G) 0 (f a) (f a) (Set.range f) :=
  ⟨RamseyC9.Graph.SimplePath.single (relation G) (f a),fun _=>⟨a,rfl⟩⟩

private def one (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (a b : Fin 6) (ne : a≠b) :
    On (relation G) 1 (f a) (f b) (Set.range f) := by
  let labels : Fin 2→Fin 6 := ![a,b]
  have distinct : Function.Injective labels := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [labels,ne,ne.symm] at h ⊢
  exact ⟨⟨f∘labels,f.injective.comp distinct,rfl,rfl,fun i=>by fin_cases i;exact clique a b ne⟩,fun i=>⟨labels i,rfl⟩⟩

private theorem two {a b : Fin 6} (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (ne : a≠b) :
    Nonempty (On (relation G) 2 (f a) (f b) (Set.range f)) := by
  obtain ⟨c,_,distinct⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset (Fin 6)).card<(Finset.univ : Finset (Fin 6)).card by simp [Finset.card_pair ne])
  have ac : a≠c := fun eq=>distinct (by simp [eq])
  have bc : b≠c := fun eq=>distinct (by simp [eq])
  let labels : Fin 3→Fin 6 := ![a,c,b]
  have inject : Function.Injective labels := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [labels,ne,ne.symm,ac,ac.symm,bc,bc.symm] at h ⊢
  refine ⟨⟨⟨f∘labels,f.injective.comp inject,rfl,rfl,?_⟩,fun i=>⟨labels i,rfl⟩⟩⟩
  intro i
  fin_cases i
  · exact clique a c ac
  exact clique c b bc.symm

private theorem close_at {W : Finset (Fin n)} (M : Shortest G f 6)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    {x y s : Fin n} {i : Fin (M.length+1)} {a b : Fin 6} {l k q : Nat}
    (fromEnd : On (relation G) l s (M.route.path.vertex i) (Set.range M.route.path.vertex))
    (middle : On (relation G) k x y (↑W : Set (Fin n)))
    (inside : On (relation G) q (f a) (f b) (Set.range f))
    (spoke : G.adj x (M.route.path.vertex i)=true)
    (first : G.adj y (f a)=true) (last : G.adj s (f b)=true) (count : l+k+q+3=13) :
    G.ContainsCycle 13 := by
  have separate : Disjoint (Set.range M.route.path.vertex) (↑W : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun z hz hW=>off z hW hz)
  have apart : Disjoint (Set.range M.route.path.vertex∪↑W) (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro z (⟨pos,rfl⟩|hW) inClique
    · exact M.route.exterior pos inClique
    exact out z hW inClique
  let duo := connect fromEnd middle separate ((G.symm _ _).trans spoke)
  have done := closes G (connect duo inside apart first) ((G.symm _ _).trans last)
  have exactLength : l+1+k+1+q+1=13 := by omega
  exact exactLength ▸ done

private theorem plain_position {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) {x y s : Fin n} {i : Fin (M.length+1)} {a : Fin 6} {l : Nat}
    (hx : x∈good C) (hy : y∈good C) (ne : x≠y) (close : l≤5)
    (fromEnd : On (relation G) l s (M.route.path.vertex i) (Set.range M.route.path.vertex))
    (spoke : G.adj x (M.route.path.vertex i)=true)
    (first : G.adj y (f a)=true) (last : G.adj s (f a)=true) :
    ¬((10-l)%2=0 ↔ sameSide C x y) := by
  intro par
  obtain ⟨Q⟩ := prescribed C hx hy ne (k:=10-l) (by omega) (by omega) par
  exact avoid (close_at M out off fromEnd Q (zero a) spoke first last (by omega))

private theorem distinct_position {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) {x y s : Fin n} {i : Fin (M.length+1)} {a b : Fin 6} {l : Nat}
    (hx : x∈good C) (hy : y∈good C) (ne : x≠y) (close : l≤5) (different : a≠b)
    (fromEnd : On (relation G) l s (M.route.path.vertex i) (Set.range M.route.path.vertex))
    (spoke : G.adj x (M.route.path.vertex i)=true)
    (first : G.adj y (f a)=true) (last : G.adj s (f b)=true) : False := by
  by_cases short : (9-l)%2=0 ↔ sameSide C x y
  · obtain ⟨Q⟩ := prescribed C hx hy ne (k:=9-l) (by omega) (by omega) short
    exact avoid (close_at M out off fromEnd Q (one clique a b different) spoke first last (by omega))
  have par : (8-l)%2=0 ↔ sameSide C x y := by
    by_cases same : sameSide C x y
    · have odd : (9-l)%2≠0 := fun even=>short ⟨fun _=>same,fun _=>even⟩
      exact ⟨fun _=>same,fun _=>by omega⟩
    have even : (9-l)%2=0 := by
      by_contra odd
      exact short ⟨fun e=>(odd e).elim,fun h=>(same h).elim⟩
    exact ⟨fun h=>(by omega : False).elim,fun h=>(same h).elim⟩
  obtain ⟨Q⟩ := prescribed C hx hy ne (k:=8-l) (by omega) (by omega) par
  obtain ⟨P⟩ := two clique different
  exact avoid (close_at M out off fromEnd Q P spoke first last (by omega))

private theorem chooseOther {x : Fin n} (many : 2≤(attachments G f x).card) (a : Fin 6) :
    ∃ b,a≠b ∧ G.adj x (f b)=true := by
  obtain ⟨b,mem,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin 6)).card<(attachments G f x).card by simp;omega)
  exact ⟨b,(show b≠a by simpa using outside).symm,attached mem⟩

theorem bound {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6) (len : M.length=11)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} {a : Fin 6}
    (hx : x∈good C) (hy : y∈good C) (ne : x≠y) (first : G.adj y (f a)=true) :
    (slots M x).card≤(if C13CliqueSixPathContacts.ends M=2 then 0 else 2) := by
  classical
  let P := M.route.path
  let S := slots M x
  let leftOther := ∃ b,a≠b ∧ G.adj M.route.x (f b)=true
  let rightOther := ∃ b,a≠b ∧ G.adj M.route.y (f b)=true
  have atLeast : leftOther ∨ rightOther := by
    by_cases diff : a=M.route.a
    · exact Or.inr ⟨M.route.b,diff ▸ M.route.distinct,M.route.last⟩
    exact Or.inl ⟨M.route.a,diff,M.route.first⟩
  have leftAlt (i : Fin (M.length+1)) (close : i.val≤5) (spoke : G.adj x (P.vertex i)=true) :
      ¬leftOther := by
    intro alt
    obtain ⟨b,diff,last⟩ := alt
    let seg := segment P 0 i (Nat.zero_le _)
    let walk : On (relation G) i.val M.route.x (P.vertex i) (Set.range P.vertex) :=
      ⟨seg.path.reframe P.first rfl,fun k=>by obtain ⟨j,_,_,eq⟩ := seg.contained k;exact ⟨j,eq⟩⟩
    exact distinct_position C M clique out off avoid hx hy ne close diff walk spoke first last
  have rightAlt (i : Fin (M.length+1)) (close : M.length-i.val≤5) (spoke : G.adj x (P.vertex i)=true) :
      ¬rightOther := by
    intro alt
    obtain ⟨b,diff,last⟩ := alt
    let seg := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
    let walk : On (relation G) (M.length-i.val) M.route.y (P.vertex i) (Set.range P.vertex) :=
      ⟨seg.path.reverse.reframe P.last rfl,fun k=>by obtain ⟨j,_,_,eq⟩ := seg.contained k.rev;exact ⟨j,eq⟩⟩
    exact distinct_position C M clique out off avoid hx hy ne close diff walk spoke first last
  have leftPlain (i : Fin (M.length+1)) (close : i.val≤5) (spoke : G.adj x (P.vertex i)=true)
      (none : ¬leftOther) : ¬((10-i.val)%2=0 ↔ sameSide C x y) := by
    have aligned : a=M.route.a := by by_contra diff;exact none ⟨M.route.a,diff,M.route.first⟩
    let seg := segment P 0 i (Nat.zero_le _)
    let walk : On (relation G) i.val M.route.x (P.vertex i) (Set.range P.vertex) :=
      ⟨seg.path.reframe P.first rfl,fun k=>by obtain ⟨j,_,_,eq⟩ := seg.contained k;exact ⟨j,eq⟩⟩
    exact plain_position C M out off avoid hx hy ne close walk spoke first (aligned.symm ▸ M.route.first)
  have rightPlain (i : Fin (M.length+1)) (close : M.length-i.val≤5) (spoke : G.adj x (P.vertex i)=true)
      (none : ¬rightOther) : ¬((10-(M.length-i.val))%2=0 ↔ sameSide C x y) := by
    have aligned : a=M.route.b := by by_contra diff;exact none ⟨M.route.b,diff,M.route.last⟩
    let seg := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
    let walk : On (relation G) (M.length-i.val) M.route.y (P.vertex i) (Set.range P.vertex) :=
      ⟨seg.path.reverse.reframe P.last rfl,fun k=>by obtain ⟨j,_,_,eq⟩ := seg.contained k.rev;exact ⟨j,eq⟩⟩
    exact plain_position C M out off avoid hx hy ne close walk spoke first (aligned.symm ▸ M.route.last)
  have countTwo (v : Nat) (contained : S⊆({v,v+2,v+4} : Finset Nat)) : S.card≤2 := by
    have size : ({v,v+2,v+4} : Finset Nat).card=3 := by simp
    have notBoth (a : v∈S) (b : v+4∈S) : False := by
      have blocked := separated (out x (good_subset C hx)) (off x (good_subset C hx)) a b (by omega)
      omega
    have strict : S⊂({v,v+2,v+4} : Finset Nat) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨contained,?_⟩
      intro eq
      exact notBoth (by simp [eq]) (by simp [eq])
    have := Finset.card_lt_card strict
    omega
  have zeroBoth (L : leftOther) (R : rightOther) : S.card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨i,_,spoke⟩ := (witnessed M x k).mp hk
    by_cases near : i.val≤5
    · exact leftAlt i near spoke L
    have iRoom := i.isLt
    exact rightAlt i (by omega) spoke R
  by_cases both : C13CliqueSixPathContacts.ends M=2
  · rw [ite_eq_left both]
    unfold C13CliqueSixPathContacts.ends at both
    have many :
        2≤(attachments G f M.route.x).card ∧ 2≤(attachments G f M.route.y).card := by
      split at both <;> split at both <;> omega
    exact le_of_eq (zeroBoth (chooseOther many.1 a) (chooseOther many.2 a))
  rw [ite_eq_right both]
  by_cases L : leftOther
  · by_cases R : rightOther
    · rw [zeroBoth L R]
      omega
    let v := if sameSide C x y then 6 else 7
    apply countTwo v
    intro k hk
    obtain ⟨i,rfl,spoke⟩ := (witnessed M x k).mp hk
    have noLeft : ¬i.val≤5 := fun h=>leftAlt i h spoke L
    have iRoom := i.isLt
    have right := rightPlain i (by omega) spoke R
    by_cases same : sameSide C x y
    · have noEven : (10-(M.length-i.val))%2≠0 := fun e=>right ⟨fun _=>same,fun _=>e⟩
      simp [v,same]
      omega
    have even : (10-(M.length-i.val))%2=0 := by
      by_contra odd
      exact right ⟨fun h=>(odd h).elim,fun h=>(same h).elim⟩
    simp [v,same]
    omega
  obtain R := atLeast.resolve_left L
  let v := if sameSide C x y then 1 else 0
  apply countTwo v
  intro k hk
  obtain ⟨i,rfl,spoke⟩ := (witnessed M x k).mp hk
  have noRight : ¬M.length-i.val≤5 := fun h=>rightAlt i h spoke R
  have iRoom := i.isLt
  have left := leftPlain i (by omega) spoke L
  by_cases same : sameSide C x y
  · have noEven : (10-i.val)%2≠0 := fun e=>left ⟨fun _=>same,fun _=>e⟩
    simp [v,same]
    omega
  have even : (10-i.val)%2=0 := by
    by_contra odd
    exact left ⟨fun h=>(odd h).elim,fun h=>(same h).elim⟩
  have small : i.val≤5 := by omega
  have exactVals : i.val=0 ∨ i.val=2 ∨ i.val=4 := by omega
  have vZero : v=0 := by simp [v,same]
  rw [vZero]
  change i.val∈({0,2,4} : Finset Nat)
  simpa only [Finset.mem_insert,Finset.mem_singleton] using exactVals

#print axioms bound
end Erdos556External.C13SixGoodAnchorSlots
