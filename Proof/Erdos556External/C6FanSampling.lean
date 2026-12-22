module
import all Erdos556External.C6FanEdgePaths
import all Erdos556External.C6FanTemplates

/-! Christian Hissibini. Attach the finite path templates to actual
core vertices and chosen actual leaves. Inactive labels are allowed
to repeat and never occur in a certified path. -/
namespace Erdos556External.C6FanSampling

open C6FanEdgePaths C6FanTemplates SimpleGraph Erdos556.OddWindows
set_option autoImplicit false
universe u

structure Sample {V : Type u} {B : SimpleGraph V} (H : Fans B) where
  shape : Shape
  vertex : Fin 6 → V
  hub : vertex 0 = H.hub
  distinct : ∀ {i j}, active shape i → active shape j → vertex i = vertex j → i = j
  core : ∀ i, active shape i → i.val < coreSize shape → vertex i ∈ H.core
  leaves : ∀ i, active shape i → coreSize shape ≤ i.val →
    ∃ ℓ : H.leaves, vertex i = ℓ.val ∧ vertex (other shape i) = H.other ℓ

theorem adjacency {V : Type u} {B : SimpleGraph V} {H : Fans B} (s : Sample H)
    {i j : Fin 6} (edge : adj s.shape i j) : B.Adj (s.vertex i) (s.vertex j) := by
  have joined {a b : Fin 6} (activeB : active s.shape b) (notCore : coreSize s.shape ≤ b.val)
      (atAnchor : a = 0 ∨ a = other s.shape b) : B.Adj (s.vertex a) (s.vertex b) := by
    obtain ⟨l, value, second⟩ := s.leaves b activeB notCore
    rw [value]
    rcases atAnchor with rfl | rfl
    · rw [s.hub]
      exact H.at_hub l
    · rw [second]
      exact H.at_other l
  rcases edge with ⟨different, hi, hj, (⟨ci, cj⟩ | ⟨cj,ij⟩ | ⟨ci,ji⟩)⟩
  · exact H.central (s.core i hi ci) (s.core j hj cj) (fun h => different (s.distinct hi hj h))
  · exact joined hj cj ij
  · exact (joined hi ci ji).symm

/-- A sampled template gives an exact actual path, with no requirement
on the values assigned to its inactive indices. -/
theorem paths {V : Type u} {B : SimpleGraph V} {H : Fans B} (s : Sample H)
    (length : Fin 3) (i j : Fin 6) (hi : active s.shape i) (hj : active s.shape j)
    (different : i ≠ j) (normal : ¬ exceptional s.shape length i j) :
    ∃ p : Path B.Adj (length.val+3),
      p.vertex ⟨0, by omega⟩ = s.vertex i ∧
      p.vertex ⟨length.val+3-1, by omega⟩ = s.vertex j :=
  (C6FanTemplates.paths B s.shape s.vertex s.distinct (adjacency s) length i j hi hj different normal).imp
    (fun _ h => ⟨h.1,h.2.1⟩)

private def readEntry {V : Type u} (entries : List V) (fallback : V) (i : Fin 6) : V :=
  entries[i.val]?.getD fallback

private def of_entries {V : Type u} {B : SimpleGraph V} (H : Fans B) (shape : Shape) (entries : List V)
    (size : entries.length = total shape) (distinct : entries.Nodup)
    (hub : readEntry entries H.hub 0 = H.hub)
    (core : ∀ i, active shape i → i.val < coreSize shape → readEntry entries H.hub i ∈ H.core)
    (leaves : ∀ i, active shape i → coreSize shape ≤ i.val →
      ∃ l : H.leaves, readEntry entries H.hub i = l.val ∧
        readEntry entries H.hub (other shape i) = H.other l) : Sample H where
  shape := shape
  vertex := readEntry entries H.hub
  hub := hub
  distinct := by
    intro i j hi hj same
    have iv : i.val < entries.length := by rw [size]; exact hi
    have jv : j.val < entries.length := by rw [size]; exact hj
    have equal : entries[i.val]'iv = entries[j.val]'jv := by
      simpa only [readEntry, List.getElem?_eq_getElem iv, List.getElem?_eq_getElem jv, Option.getD_some] using same
    exact Fin.ext (distinct.eq_of_getElem_eq iv jv equal)
  core := core
  leaves := leaves

private theorem apart_from_leaf {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {x : V} (hx : x ∈ H.core) (l : H.leaves) : x ≠ l.val := by
  intro eq
  exact Set.disjoint_left.1 H.separate hx (eq.symm ▸ l.property)

/-- The triangle sample containing one actual leaf from each side. -/
theorem triangle_one_each {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {a b : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (ab : a ≠ b)
    (left right : H.leaves) (leftAt : H.other left = a) (rightAt : H.other right = b) :
    ∃ s : Sample H, s.shape = 0 ∧ s.vertex 1 = a ∧ s.vertex 2 = b ∧
      s.vertex 3 = left.val ∧ s.vertex 4 = right.val := by
  have hubA : H.hub ≠ a := fun h => H.other_ne left (leftAt.trans h.symm)
  have hubB : H.hub ≠ b := fun h => H.other_ne right (rightAt.trans h.symm)
  have different : left.val ≠ right.val := by
    intro eq
    exact ab (leftAt.symm.trans ((congrArg H.other (Subtype.ext eq)).trans rightAt))
  let entries := [H.hub,a,b,left.val,right.val]
  have distinct : entries.Nodup := by
    simp [entries, List.nodup_cons, hubA, hubB, ab, apart_from_leaf H H.hub_mem left,
      apart_from_leaf H H.hub_mem right, apart_from_leaf H ha left, apart_from_leaf H ha right,
      apart_from_leaf H hb left, apart_from_leaf H hb right, different]
  have central (i : Fin 6) (hi : active 0 i) (hc : i.val < coreSize 0) :
      readEntry entries H.hub i ∈ H.core := by
    fin_cases i <;> simp_all [readEntry,entries,coreSize,active,total,H.hub_mem]
  have leafImages (i : Fin 6) (hi : active 0 i) (hl : coreSize 0 ≤ i.val) :
      ∃ l : H.leaves, readEntry entries H.hub i = l.val ∧
        readEntry entries H.hub (other 0 i) = H.other l := by
    fin_cases i <;> simp [active,total,coreSize] at hi hl
    · exact ⟨left,rfl,leftAt.symm⟩
    · exact ⟨right,rfl,rightAt.symm⟩
  exact ⟨of_entries H 0 entries rfl distinct rfl central leafImages,rfl,rfl,rfl,rfl,rfl⟩

/-- The triangle sample containing two distinct leaves from the first side. -/
theorem triangle_two_left {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {a b : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (ab : a ≠ b)
    (first second right : H.leaves) (firstAt : H.other first = a)
    (secondAt : H.other second = a) (rightAt : H.other right = b) (different : first.val ≠ second.val) :
    ∃ s : Sample H, s.shape = 1 ∧ s.vertex 1 = a ∧ s.vertex 2 = b ∧
      s.vertex 3 = first.val ∧ s.vertex 4 = second.val ∧ s.vertex 5 = right.val := by
  have hubA : H.hub ≠ a := fun h => H.other_ne first (firstAt.trans h.symm)
  have hubB : H.hub ≠ b := fun h => H.other_ne right (rightAt.trans h.symm)
  have notRight (l : H.leaves) (lh : H.other l = a) : l.val ≠ right.val := by
    intro eq
    exact ab (lh.symm.trans ((congrArg H.other (Subtype.ext eq)).trans rightAt))
  let entries := [H.hub,a,b,first.val,second.val,right.val]
  have distinct : entries.Nodup := by
    simp [entries, List.nodup_cons, hubA, hubB, ab, different, notRight first firstAt, notRight second secondAt,
      apart_from_leaf H H.hub_mem first, apart_from_leaf H H.hub_mem second, apart_from_leaf H H.hub_mem right,
      apart_from_leaf H ha first, apart_from_leaf H ha second, apart_from_leaf H ha right,
      apart_from_leaf H hb first, apart_from_leaf H hb second, apart_from_leaf H hb right]
  have central (i : Fin 6) (hi : active 1 i) (hc : i.val < coreSize 1) :
      readEntry entries H.hub i ∈ H.core := by
    fin_cases i <;> simp_all [readEntry,entries,coreSize,active,total,H.hub_mem]
  have leafImages (i : Fin 6) (hi : active 1 i) (hl : coreSize 1 ≤ i.val) :
      ∃ l : H.leaves, readEntry entries H.hub i = l.val ∧
        readEntry entries H.hub (other 1 i) = H.other l := by
    fin_cases i <;> simp [active,total,coreSize] at hi hl
    · exact ⟨first,rfl,firstAt.symm⟩
    · exact ⟨second,rfl,secondAt.symm⟩
    · exact ⟨right,rfl,rightAt.symm⟩
  exact ⟨of_entries H 1 entries rfl distinct rfl central leafImages,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Sample the actual endpoints of a path in the two fans of a
triangle core, preserving which of the two anchors is used. -/
theorem triangle_endpoints {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {a b : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (ab : a ≠ b)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b)
    (onlyAnchors : ∀ l, H.other l = a ∨ H.other l = b)
    (leftExists : ∃ l, H.other l = a) (rightExists : ∃ l, H.other l = b)
    {x y : V} (hx : x ∈ B.support) (hy : y ∈ B.support) (xy : x ≠ y) :
    ∃ s : Sample H, (s.shape = 0 ∨ s.shape = 1) ∧
      ((s.vertex 1 = a ∧ s.vertex 2 = b) ∨ (s.vertex 1 = b ∧ s.vertex 2 = a)) ∧
      ∃ i j : Fin 6, active s.shape i ∧ active s.shape j ∧ s.vertex i = x ∧ s.vertex j = y := by
  classical
  let side (anchor v : V) : Prop := ∃ l : H.leaves, l.val = v ∧ H.other l = anchor
  have leafSide (l : H.leaves) : side a l.val ∨ side b l.val :=
    (onlyAnchors l).imp (fun h => ⟨l,rfl,h⟩) (fun h => ⟨l,rfl,h⟩)
  have location {v : V} (hv : v ∈ B.support) : v = H.hub ∨ v = a ∨ v = b ∨ side a v ∨ side b v := by
    obtain ⟨w, edge⟩ := (mem_support B).1 hv
    rcases H.cases_adj edge with ⟨first,_⟩ | ⟨leaf,rfl,_⟩ | ⟨leaf,_,rfl | rfl⟩
    · rcases onlyCore v first with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (leafSide leaf)))
    · exact .inl rfl
    · rcases onlyAnchors leaf with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
  by_cases bothLeft : side a x ∧ side a y
  · obtain ⟨⟨l₁,xAt,first⟩,⟨l₂,yAt,second⟩⟩ := bothLeft
    obtain ⟨r,rightAt⟩ := rightExists
    have different : l₁.val ≠ l₂.val := fun h => xy (xAt.symm.trans (h.trans yAt))
    obtain ⟨s,shape,one,two,three,four,_⟩ :=
      triangle_two_left H ha hb ab l₁ l₂ r first second rightAt different
    exact ⟨s,.inr shape,.inl ⟨one,two⟩,3,4,
      by rw [shape]; decide, by rw [shape]; decide,three.trans xAt,four.trans yAt⟩
  by_cases bothRight : side b x ∧ side b y
  · obtain ⟨⟨r₁,xAt,first⟩,⟨r₂,yAt,second⟩⟩ := bothRight
    obtain ⟨l,leftAt⟩ := leftExists
    have different : r₁.val ≠ r₂.val := fun h => xy (xAt.symm.trans (h.trans yAt))
    obtain ⟨s,shape,one,two,three,four,_⟩ :=
      triangle_two_left H hb ha ab.symm r₁ r₂ l first second leftAt different
    exact ⟨s,.inr shape,.inr ⟨one,two⟩,3,4,
      by rw [shape]; decide, by rw [shape]; decide,three.trans xAt,four.trans yAt⟩
  have chooseOne (anchor : V) (nonempty : ∃ l, H.other l = anchor)
      (notBoth : ¬ (side anchor x ∧ side anchor y)) :
      ∃ l, H.other l = anchor ∧ (side anchor x → l.val = x) ∧ (side anchor y → l.val = y) := by
    by_cases sx : side anchor x
    · obtain ⟨l,exactX,attach⟩ := sx
      exact ⟨l,attach,fun _ => exactX,fun sy => (notBoth ⟨⟨l,exactX,attach⟩,sy⟩).elim⟩
    by_cases sy : side anchor y
    · obtain ⟨l,exactY,attach⟩ := sy
      exact ⟨l,attach,fun xx => (sx xx).elim,fun _ => exactY⟩
    obtain ⟨l,attach⟩ := nonempty
    exact ⟨l,attach,fun xx => (sx xx).elim,fun yy => (sy yy).elim⟩
  obtain ⟨l,lAt,lx,ly⟩ := chooseOne a leftExists bothLeft
  obtain ⟨r,rAt,rx,ry⟩ := chooseOne b rightExists bothRight
  obtain ⟨s,shape,one,two,three,four⟩ := triangle_one_each H ha hb ab l r lAt rAt
  have chosen {v : V} (hv : v ∈ B.support)
      (left : side a v → l.val = v) (right : side b v → r.val = v) :
      ∃ i, active s.shape i ∧ s.vertex i = v := by
    rcases location hv with hub | first | second | leftLeaf | rightLeaf
    · exact ⟨0,by rw [shape]; decide,s.hub.trans hub.symm⟩
    · exact ⟨1,by rw [shape]; decide,one.trans first.symm⟩
    · exact ⟨2,by rw [shape]; decide,two.trans second.symm⟩
    · exact ⟨3,by rw [shape]; decide,three.trans (left leftLeaf)⟩
    · exact ⟨4,by rw [shape]; decide,four.trans (right rightLeaf)⟩
  obtain ⟨i,hi,atI⟩ := chosen hx lx rx
  obtain ⟨j,hj,atJ⟩ := chosen hy ly ry
  exact ⟨s,.inl shape,.inl ⟨one,two⟩,i,j,hi,hj,atI,atJ⟩

private theorem clique_sample {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {a b c : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (hc : c ∈ H.core)
    (hubA : H.hub ≠ a) (hubB : H.hub ≠ b) (hubC : H.hub ≠ c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (chosen : List H.leaves) (length : chosen.length ≤ 2) (noDuplicates : chosen.Nodup)
    (attachment : ∀ l : H.leaves, H.other l = a) :
    ∃ s : Sample H, s.shape.val = 2+chosen.length ∧ s.vertex 1 = a ∧ s.vertex 2 = b ∧ s.vertex 3 = c ∧
      ∀ l ∈ chosen, ∃ i : Fin 6, active s.shape i ∧ s.vertex i = l.val := by
  let shape : Shape := ⟨2+chosen.length, by omega⟩
  have shapeLower : 2 ≤ shape.val := by dsimp only [shape]; omega
  have corner : coreSize shape = 4 := if_neg (by omega)
  have sizeAll : total shape = 4+chosen.length := by
    unfold total
    rw [if_neg (by omega : shape.val ≠ 0), if_neg (by omega : shape.val ≠ 1)]
    dsimp only [shape]
    omega
  let core := [H.hub,a,b,c]
  let entries := core ++ chosen.map Subtype.val
  have entriesSize : entries.length = total shape := by
    simp [entries,core,sizeAll] <;> omega
  have distinct : entries.Nodup := by
    apply List.nodup_append.2
    refine ⟨by simp [core,List.nodup_cons,hubA,hubB,hubC,ab,ac,bc],
      List.Nodup.map Subtype.val_injective noDuplicates, ?_⟩
    intro x hx y hy
    obtain ⟨l,_,rfl⟩ := List.mem_map.1 hy
    have central : x ∈ H.core := by
      simp only [core,List.mem_cons,List.mem_nil_iff,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact H.hub_mem
      · exact ha
      · exact hb
      · exact hc
    exact apart_from_leaf H central l
  have centralLabel (i : Fin 6) (hi : active shape i) (small : i.val < coreSize shape) :
      readEntry entries H.hub i ∈ H.core := by
    rw [corner] at small
    fin_cases i <;> simp_all [readEntry,entries,core,H.hub_mem]
  have labelTail (j : Nat) (jh : j < chosen.length) (i : Fin 6) (same : i.val = 4+j) :
      readEntry entries H.hub i = (chosen[j]'jh).val := by
    have bound : core.length ≤ i.val := by simp [core]; omega
    have diff : i.val-core.length = j := by simp [core]; omega
    simp only [readEntry,entries,List.getElem?_append_right bound,diff,List.getElem?_map,
      List.getElem?_eq_getElem jh,Option.map_some,Option.getD_some]
  have leafLabels (i : Fin 6) (hi : active shape i) (outside : coreSize shape ≤ i.val) :
      ∃ l : H.leaves, readEntry entries H.hub i = l.val ∧
        readEntry entries H.hub (other shape i) = H.other l := by
    rw [corner] at outside
    have upper : i.val < 4+chosen.length := by simpa only [active,sizeAll] using hi
    have inTail : i.val-4 < chosen.length := by omega
    have otherLabel : other shape i = 1 := by
      unfold other
      have impossible : ¬ ((shape.val = 0 ∧ i.val = 4) ∨ (shape.val = 1 ∧ i.val = 5)) := by
        rintro (⟨zero,_⟩ | ⟨one,_⟩) <;> omega
      simp only [if_neg impossible]
    refine ⟨chosen[i.val-4]'inTail, labelTail _ inTail i (by omega), ?_⟩
    rw [otherLabel]
    exact (attachment _).symm
  let s := of_entries H shape entries entriesSize distinct rfl centralLabel leafLabels
  refine ⟨s,rfl,rfl,rfl,rfl,?_⟩
  intro l hl
  obtain ⟨j,jh,found⟩ := List.mem_iff_getElem.1 hl
  let i : Fin 6 := ⟨4+j,by omega⟩
  have present : active s.shape i := by
    change 4+j < total shape
    rw [sizeAll]
    omega
  exact ⟨i,present,(labelTail j jh i rfl).trans (congrArg Subtype.val found)⟩

/-- Sample an actual pair in the clique core and its common-neighbour
fan, using zero leaves only when the actual fan is empty. -/
theorem clique_endpoints {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {a b c : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (hc : c ∈ H.core)
    (hubA : H.hub ≠ a) (hubB : H.hub ≠ b) (hubC : H.hub ≠ c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b ∨ v = c)
    (attachment : ∀ l : H.leaves, H.other l = a)
    {x y : V} (hx : x ∈ B.support) (hy : y ∈ B.support) (xy : x ≠ y) :
    ∃ s : Sample H, 2 ≤ s.shape.val ∧ s.vertex 1 = a ∧ s.vertex 2 = b ∧ s.vertex 3 = c ∧
      (s.shape.val = 2 → H.leaves = ∅) ∧
      ∃ i j : Fin 6, active s.shape i ∧ active s.shape j ∧ s.vertex i = x ∧ s.vertex j = y := by
  classical
  have select : ∃ ls : List H.leaves, ls.length ≤ 2 ∧ ls.Nodup ∧
      (ls = [] → H.leaves = ∅) ∧
      (x ∈ H.leaves → ∃ l ∈ ls, l.val = x) ∧ (y ∈ H.leaves → ∃ l ∈ ls, l.val = y) := by
    by_cases xl : x ∈ H.leaves
    · let first : H.leaves := ⟨x,xl⟩
      by_cases yl : y ∈ H.leaves
      · let second : H.leaves := ⟨y,yl⟩
        have distinct : first ≠ second := fun h => xy (congrArg Subtype.val h)
        exact ⟨[first,second],by simp,by simp [List.nodup_cons,distinct],by simp,
          fun _ => ⟨first,by simp,rfl⟩,fun _ => ⟨second,by simp,rfl⟩⟩
      · exact ⟨[first],by simp,by simp,by simp,fun _ => ⟨first,by simp,rfl⟩,fun h => (yl h).elim⟩
    by_cases yl : y ∈ H.leaves
    · let second : H.leaves := ⟨y,yl⟩
      exact ⟨[second],by simp,by simp,by simp,fun h => (xl h).elim,fun _ => ⟨second,by simp,rfl⟩⟩
    by_cases empty : H.leaves = ∅
    · exact ⟨[],by simp,by simp,fun _ => empty, fun h => (xl h).elim, fun h => (yl h).elim⟩
    obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.2 empty
    exact ⟨[⟨v,hv⟩],by simp,by simp,by simp,fun h => (xl h).elim,fun h => (yl h).elim⟩
  obtain ⟨ls,length,distinct,empty,leafX,leafY⟩ := select
  obtain ⟨s,count,one,two,three,leaves⟩ :=
    clique_sample H ha hb hc hubA hubB hubC ab ac bc ls length distinct attachment
  have totalShape : total s.shape = 4+ls.length := by
    unfold total
    rw [if_neg (by omega : s.shape.val ≠ 0), if_neg (by omega : s.shape.val ≠ 1), count]
    omega
  have chosen {v : V} (hv : v ∈ B.support) (included : v ∈ H.leaves → ∃ l ∈ ls, l.val = v) :
      ∃ i : Fin 6, active s.shape i ∧ s.vertex i = v := by
    have atCore (central : v ∈ H.core) : ∃ i : Fin 6, active s.shape i ∧ s.vertex i = v := by
      rcases onlyCore v central with hub | first | second | third
      · exact ⟨0,by change 0 < total s.shape; omega,s.hub.trans hub.symm⟩
      · exact ⟨1,by change 1 < total s.shape; omega,one.trans first.symm⟩
      · exact ⟨2,by change 2 < total s.shape; omega,two.trans second.symm⟩
      · exact ⟨3,by change 3 < total s.shape; omega,three.trans third.symm⟩
    obtain ⟨w,edge⟩ := (mem_support B).1 hv
    rcases H.cases_adj edge with ⟨inside,_⟩ | ⟨l,found,_⟩ | ⟨l,_,rfl | rfl⟩
    · exact atCore inside
    · obtain ⟨chosen,mem,loc⟩ := included (found.symm ▸ l.property)
      obtain ⟨i,hi,target⟩ := leaves chosen mem
      exact ⟨i,hi,target.trans loc⟩
    · exact atCore H.hub_mem
    · exact atCore (H.other_mem l)
  obtain ⟨i,hi,first⟩ := chosen hx leafX
  obtain ⟨j,hj,last⟩ := chosen hy leafY
  refine ⟨s,by omega,one,two,three,?_,i,j,hi,hj,first,last⟩
  intro zero
  exact empty (List.length_eq_zero_iff.1 (by omega : ls.length = 0))

#check paths
#check triangle_one_each
#check triangle_two_left
#check triangle_endpoints
#check clique_endpoints
#print axioms paths
#print axioms triangle_one_each
#print axioms triangle_two_left
#print axioms triangle_endpoints
#print axioms clique_endpoints

end Erdos556External.C6FanSampling
