module
import all C13CliqueEightOffRows
import all C13CliqueEightPathContacts

/-! Christian Hissibini, private. Two orientations of the same
physical return and the four-edge contradictions for exterior rows. -/
namespace Erdos556External.C13CliqueEightBonusGeometry

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueEightLongRows C13CliqueEightOffRows
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 8 ↪ Fin n}

def reverse (M : Shortest G f 4) : Shortest G f 4 :=
  ⟨M.length,M.above,⟨M.route.y,M.route.x,M.route.b,M.route.a,M.route.distinct.symm,
    M.route.last,M.route.first,M.route.path.reverse,
    fun i=>M.route.exterior i.rev⟩,M.minimal⟩

theorem fresh_reverse (M : Shortest G f 4) {z : Fin n}
    (fresh : z∉Set.range M.route.path.vertex) : z∉Set.range (reverse M).route.path.vertex := by
  rintro ⟨i,eq⟩
  exact fresh ⟨i.rev,eq⟩

theorem in_reverse (M : Shortest G f 4) (z : Fin n) (t : Nat) (fit : t≤M.length) :
    t∈slots (reverse M) z ↔ M.length-t∈slots M z := by
  constructor
  · intro ht
    obtain ⟨i,eq,edge⟩ := (witnessed (reverse M) z t).mp ht
    have oriented : i.rev.val=M.length-t := by
      change i.val=t at eq
      rw [Fin.val_rev]
      change M.length+1-(i.val+1)=M.length-t
      omega
    exact (witnessed M z _).mpr ⟨i.rev,oriented,edge⟩
  intro ht
  obtain ⟨i,eq,edge⟩ := (witnessed M z _).mp ht
  have oriented : i.rev.val=t := by rw [Fin.val_rev];simp;omega
  apply (witnessed (reverse M) z t).mpr
  refine ⟨i.rev,oriented,?_⟩
  change G.adj z (M.route.path.vertex i.rev.rev)=true
  rwa [Fin.rev_rev]

theorem reverse_left (M : Shortest G f 4) (long : 11≤M.length) {z : Fin n}
    (seen : slots M z={M.length-2,M.length-1,M.length}) :
    slots (reverse M) z={0,1,2} := by
  classical
  ext q
  by_cases fit : q≤M.length
  · rw [in_reverse M z q fit,seen]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have missing : q∉slots (reverse M) z := by
    intro h
    obtain ⟨i,eq,_⟩ := (witnessed (reverse M) z q).mp h
    have bound := i.isLt
    change i.val<M.length+1 at bound
    omega
  simp only [missing,Finset.mem_insert,Finset.mem_singleton,false_iff]
  omega

theorem reverse_mixed (M : Shortest G f 4) (long : 11≤M.length) {z : Fin n}
    (seen : slots M z={0,M.length-1,M.length}) :
    slots (reverse M) z={0,1,M.length} := by
  classical
  ext q
  by_cases fit : q≤M.length
  · rw [in_reverse M z q fit,seen]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have missing : q∉slots (reverse M) z := by
    intro h
    obtain ⟨i,eq,_⟩ := (witnessed (reverse M) z q).mp h
    have bound := i.isLt
    change i.val<M.length+1 at bound
    omega
  simp only [missing,Finset.mem_insert,Finset.mem_singleton,false_iff]
  omega

theorem four (G : Graph n) (f : Fin 8 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (a b c d e : Fin n) (once : [a,b,c,d,e].Nodup)
    (outside : ∀ z∈[a,b,c,d,e],z∉Set.range f)
    (ab : G.adj a b=true) (bc : G.adj b c=true)
    (cd : G.adj c d=true) (de : G.adj d e=true)
    (u v : Fin 8) (ne : u≠v) (first : G.adj a (f u)=true) (last : G.adj e (f v)=true) :
    G.ContainsCycle 13 := by
  let word : Fin 5 → Fin n := ![a,b,c,d,e]
  have inj : Function.Injective word := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at once
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [word] at eq ⊢ <;> omega
  let path : (relation G).SimplePath 4 a e := ⟨word,inj,rfl,rfl,by
    intro i
    change G.adj (word i.castSucc) (word i.succ)=true
    fin_cases i <;> assumption⟩
  have clean (i : Fin 5) : path.vertex i∉Set.range f := by
    apply outside
    change word i∈[a,b,c,d,e]
    fin_cases i <;> simp [word]
  exact forbidden_length G f clique (by decide) (by decide) ⟨a,e,u,v,ne,first,last,path,clean⟩

theorem attached_slot (M : Shortest G f 4) {z : Fin n} (i : Fin (M.length+1))
    (hit : i.val∈slots M z) : G.adj z (labels M i)=true := by
  obtain ⟨j,h,adj⟩ := (witnessed M z i.val).mp hit
  exact Fin.ext h ▸ adj

theorem mixed_unique (M : Shortest G f 4) (long : 11≤M.length)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (xOut : x∉Set.range f) (yOut : y∉Set.range f)
    (xOff : x∉Set.range M.route.path.vertex) (yOff : y∉Set.range M.route.path.vertex)
    (xSlots : slots M x={0,1,M.length}) (ySlots : slots M y={0,1,M.length}) : x=y := by
  classical
  by_contra ne
  let p := M.length
  let V := labels M
  let t : Fin (p+1) := ⟨1,by omega⟩
  let c := V t
  let a := V 0
  let e := V (Fin.last p)
  have aEq : a=M.route.x := M.route.path.first
  have eEq : e=M.route.y := M.route.path.last
  have bound (z : Fin n) (hz : z∉Set.range M.route.path.vertex) (k : Fin (p+1)) : V k≠z :=
    fun eq=>hz ⟨k,eq⟩
  have ac : a≠c := fun eq=>by have h := congrArg Fin.val (V.injective eq);simp [t] at h
  have ae : a≠e := fun eq=>by have h := congrArg Fin.val (V.injective eq);change 0=p at h;omega
  have ce : c≠e := fun eq=>by have h := congrArg Fin.val (V.injective eq);change 1=p at h;omega
  have ax : G.adj a x=true := (G.symm _ _).trans
    (attached_slot M (z:=x) 0 (by change 0∈slots M x;rw [xSlots];simp))
  have xc : G.adj x c=true :=
    attached_slot M t (by change 1∈slots M x;rw [xSlots];simp)
  have cy : G.adj c y=true := (G.symm _ _).trans
    (attached_slot M t (by change 1∈slots M y;rw [ySlots];simp))
  have ye : G.adj y e=true :=
    attached_slot M (Fin.last p) (by change p∈slots M y;rw [ySlots];simp [p])
  have pairs : [a,x,c,y,e].Nodup := by
    have axN := bound x xOff 0
    have ayN := bound y yOff 0
    have cxN := bound x xOff t
    have cyN := bound y yOff t
    have exN := bound x xOff (Fin.last p)
    have eyN := bound y yOff (Fin.last p)
    change a≠x at axN
    change a≠y at ayN
    change c≠x at cxN
    change c≠y at cyN
    change e≠x at exN
    change e≠y at eyN
    simp [List.nodup_cons,axN,ayN,cxN.symm,cyN,exN.symm,eyN.symm,ac,ae,ce,ne]
  apply avoid
  refine four G f clique a x c y e pairs ?_ ax xc cy ye M.route.a M.route.b M.route.distinct
    (aEq.symm ▸ M.route.first) (eEq.symm ▸ M.route.last)
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact M.route.exterior 0
    · exact xOut
    · exact M.route.exterior t
    · exact yOut
    exact M.route.exterior (Fin.last p)

theorem only_end_anchor (M : Shortest G f 4) (long : 11≤M.length)
    {z : Fin n} (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (seen : slots M z={0,1,2}) {b : Fin 8} (touch : G.adj z (f b)=true) :
    b=M.route.b := by
  by_contra separate
  let i : Fin (M.length+1) := ⟨2,by omega⟩
  have edge := attached_slot M i (by change 2∈slots M z;rw [seen];simp)
  exact C13CliqueEightLongGeometry.no_late_attachment M i (by change 2≤2;decide)
    (by change 2+3≤M.length;omega) z out off edge b M.route.b touch M.route.last separate

theorem near_not_marked (M : Shortest G f 4) (long : 11≤M.length)
    {z : Fin n} (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (seen : slots M z={0,1,2}) : (attachments G f z).card≤1 := by
  classical
  have contained : attachments G f z⊆{M.route.b} := by
    intro b hit
    exact Finset.mem_singleton.mpr (only_end_anchor M long out off seen (attached hit))
  exact (Finset.card_le_card contained).trans (by simp)

theorem near_no_marked_edge (M : Shortest G f 4) (long : 11≤M.length)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (xOut : x∉Set.range f) (yOut : y∉Set.range f)
    (xOff : x∉Set.range M.route.path.vertex) (yOff : y∉Set.range M.route.path.vertex)
    (seen : slots M x={0,1,2}) (marked : 2≤(attachments G f y).card) :
    G.adj x y≠true := by
  classical
  intro xy
  let p := M.length
  let V := labels M
  let i : Fin (p+1) := ⟨1,by omega⟩
  let j : Fin (p+1) := ⟨2,by omega⟩
  let a := V 0
  let b := V i
  let c := V j
  have neq : x≠y := by
    rintro rfl
    simp [G.loopless] at xy
  have abN : a≠b := fun eq=>by have h := congrArg Fin.val (V.injective eq);simp [i] at h
  have acN : a≠c := fun eq=>by have h := congrArg Fin.val (V.injective eq);simp [j] at h
  have bcN : b≠c := fun eq=>by have h := congrArg Fin.val (V.injective eq);simp [i,j] at h
  have fresh (z : Fin n) (hz : z∉Set.range M.route.path.vertex) (i : Fin (p+1)) : V i≠z :=
    fun eq=>hz ⟨i,eq⟩
  have ax := fresh x xOff 0
  have ay := fresh y yOff 0
  have bx := fresh x xOff i
  have by' := fresh y yOff i
  have cx := fresh x xOff j
  have cy := fresh y yOff j
  change a≠x at ax
  change a≠y at ay
  change b≠x at bx
  change b≠y at by'
  change c≠x at cx
  change c≠y at cy
  have stock : ({M.route.a} : Finset (Fin 8)).card < (attachments G f y).card := by
    simp
    omega
  obtain ⟨v,hit,diff⟩ := Finset.exists_mem_notMem_of_card_lt_card stock
  have distinct : M.route.a≠v := fun eq=>diff (by simp [eq])
  have ab : G.adj a b=true := M.route.path.consecutive ⟨0,by omega⟩
  have bc : G.adj b c=true := M.route.path.consecutive ⟨1,by omega⟩
  have cxEdge : G.adj c x=true := (G.symm _ _).trans
    (attached_slot M j (by change 2∈slots M x;rw [seen];simp))
  have once : [a,b,c,x,y].Nodup := by
    simp [List.nodup_cons,abN,acN,bcN,ax,ay,bx,by',cx,cy,neq]
  apply avoid
  have eq : a=M.route.x := M.route.path.first
  refine four G f clique a b c x y once ?_ ab bc cxEdge xy M.route.a v distinct
    (eq.symm ▸ M.route.first) (attached hit)
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact M.route.exterior 0
    · exact M.route.exterior i
    · exact M.route.exterior j
    · exact xOut
    exact yOut

#print axioms mixed_unique
#print axioms only_end_anchor
#print axioms near_not_marked
#print axioms near_no_marked_edge
end Erdos556External.C13CliqueEightBonusGeometry
