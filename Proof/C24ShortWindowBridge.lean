module
import all ShortAssignedBridge

namespace Erdos556External.C24ShortWindowBridge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence ShortExteriorSplice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u

private theorem from_route {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    {k : Nat} (i j : Fin (p+1)) (gap : j.val=i.val+k+1)
    {x y : Outside P} (W : (GraphPathComponents.outsideGraph G P).Walk x y)
    (room : W.length≤6+k) (distance : k≤(GraphPathComponents.outsideGraph G P).dist x y)
    (enter : G.Adj (P.vertex i) x.val) (leave : G.Adj y.val (P.vertex j)) : ExtendsBy P 8 := by
  obtain ⟨Q, hQ⟩ := W.reachable.exists_walk_length_eq_dist
  have short := (GraphPathComponents.outsideGraph G P).dist_le W
  exact insert_between G P i j (by omega) Q (by omega) (by omega)
    (Q.isPath_of_length_eq_dist hQ) enter leave

theorem linked {V : Type u} [Fintype V] {p δ margin : Nat} (G : SimpleGraph V)
    (minimum : ∀ w,δ≤degree G.Adj w) (stock : p+1<δ)
    (density : Fintype.card V+margin≤4*δ)
    (room : p+3-margin<2*(δ-(p+2)/2))
    (P : Path G.Adj (p+1)) (offset : Nat) (pLong : offset+3≤p)
    (connected : (GraphPathComponents.outsideGraph G P).Preconnected)
    (noGrowth : ¬ExtendsBy P 8) (x y : Outside P) (distinct : x.val≠y.val)
    (first : G.Adj (P.vertex ⟨offset+0,by omega⟩) x.val)
    (last : G.Adj y.val (P.vertex ⟨offset+3,by omega⟩))
    (noCrossX : ¬G.Adj x.val (P.vertex ⟨offset+2,by omega⟩))
    (noCrossY : ¬G.Adj y.val (P.vertex ⟨offset+1,by omega⟩)) : G.Adj x.val y.val := by
  classical
  by_contra noEdge
  have absent : ¬Extends P := by
    rintro ⟨d,positive,small,Q,enter,leave⟩
    exact noGrowth ⟨d,positive,by omega,Q,enter,leave⟩
  let anchor := beacon P offset (by omega) x.val y.val
  let R (r : Fin 4) (z : Outside P) := G.Adj (anchor r) z.val
  let A := Σ r : Fin 4,{z : Outside P // R r z}
  let Miss := {z : Outside P // ∀ r,¬R r z}
  have missesX (r : Fin 4) : ¬R r x := by
    fin_cases r
    · exact G.irrefl
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P x.val x.property ⟨offset+0,by omega⟩ ⟨offset+1,by omega⟩ rfl first.symm e.symm)
    · exact fun e=>noCrossX e.symm
    exact fun e=>noEdge e.symm
  have missesY (r : Fin 4) : ¬R r y := by
    fin_cases r
    · exact noEdge
    · exact fun e=>noCrossY e.symm
    · intro e
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
        P y.val y.property ⟨offset+2,by omega⟩ ⟨offset+3,by omega⟩ rfl e.symm last)
    exact G.irrefl
  have rows_unique (r s : Fin 4) (z : Outside P) (hr : R r z) (hs : R s z) : r=s := by
    by_contra ne
    have differentIndices : r.val≠s.val := fun v=>ne (Fin.ext v)
    by_cases increasing : r.val<s.val
    · exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
        P offset (by omega) x.val y.val distinct x.property y.property first last r s increasing
        z.val z.property hr hs)
    exact absent (from_common_neighbor (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P offset (by omega) x.val y.val distinct x.property y.property first last s r (by omega)
      z.val z.property hs hr)
  let send : A ⊕ Miss → Outside P := Sum.elim (fun a=>a.2.val) Subtype.val
  have once : Function.Injective send := by
    rintro (⟨r,a⟩|a) (⟨s,b⟩|b) same
    · have vertices : a.val=b.val := same
      have equal : r=s := rows_unique r s a.val a.property (vertices ▸ b.property)
      subst s
      exact congrArg Sum.inl (congrArg (Sigma.mk r) (Subtype.ext vertices))
    · exact (b.property r ((show a.val=b.val from same) ▸ a.property)).elim
    · exact (a.property s ((show b.val=a.val from same.symm) ▸ b.property)).elim
    exact congrArg Sum.inr (Subtype.ext same)
  have count := Fintype.card_le_of_injective send once
  have members (r : Fin 4) : Fintype.card {z : Outside P // R r z}=outsideContacts P (anchor r) := rfl
  have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp only [Fintype.card_sum,A,Fintype.card_sigma,members] at count
  simp [four,anchor,beacon] at count
  have countX : contacts P x.val+contacts P (P.vertex ⟨offset+1,by omega⟩)≤p+2 := by
    by_contra! more
    exact absent (insert_one (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P offset (by omega) x.val x.property first (by change p+3≤contacts P x.val+contacts P (P.vertex ⟨offset+1,by omega⟩);omega))
  have countY : contacts P y.val+contacts P (P.vertex ⟨offset+2,by omega⟩)≤p+2 := by
    by_contra! more
    exact absent (insert_one_right (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P (offset+2) (by omega) y.val y.property last.symm (by change p+3≤contacts P y.val+contacts P (P.vertex ⟨offset+2,by omega⟩);omega))
  have dx := degree_split P x.val
  have d1 := degree_split P (P.vertex ⟨offset+1,by omega⟩)
  have d2 := degree_split P (P.vertex ⟨offset+2,by omega⟩)
  have dy := degree_split P y.val
  have mX := minimum x.val
  have m1 := minimum (P.vertex ⟨offset+1,by omega⟩)
  have m2 := minimum (P.vertex ⟨offset+2,by omega⟩)
  have mY := minimum y.val
  have physical := card_outside P
  let L (z : Outside P) := R 0 z ∨ R 1 z
  let K (z : Outside P) := R 2 z ∨ R 3 z
  have leftCases (z : Outside P) : L z ↔ R 0 z ∨ R 1 z := Iff.rfl
  have rightCases (z : Outside P) : K z ↔ R 2 z ∨ R 3 z := Iff.rfl
  have readMiss (z : Outside P) (none : ¬L z ∧ ¬K z) (r : Fin 4) : ¬R r z := by
    have left := (leftCases z).not.mp none.1
    have right := (rightCases z).not.mp none.2
    fin_cases r
    · exact fun h=>left (Or.inl h)
    · exact fun h=>left (Or.inr h)
    · exact fun h=>right (Or.inl h)
    exact fun h=>right (Or.inr h)
  have missCard : Fintype.card {z // ¬L z ∧ ¬K z}≤Fintype.card Miss := by
    let f (z : {v // ¬L v ∧ ¬K v}) : Miss := ⟨z.val,readMiss z.val z.property⟩
    exact Fintype.card_le_of_injective f (fun _ _ equal=>Subtype.ext (congrArg (fun v : Miss=>v.val) equal))
  have price : Fintype.card {z // ¬L z ∧ ¬K z}+margin≤p+3 := by omega
  have existRow (r : Fin 4) : ∃ z,R r z := by
    have enough := minimum (anchor r)
    have equal := degree_split P (anchor r)
    have cap := contacts_bound P (anchor r)
    have nonempty : 0<Fintype.card {z : Outside P // R r z} := by rw [members];omega
    obtain ⟨z⟩ := Fintype.card_pos_iff.mp nonempty
    exact ⟨z.val,z.property⟩

  obtain ⟨a,leftA⟩ := existRow 1
  obtain ⟨b,rightB⟩ := existRow 2
  let H := GraphPathComponents.outsideGraph G P
  have outMin (v : Outside P) : δ-(p+2)/2≤degree H.Adj v := by
    have inside := BicycleLengthBound.contacts_sparse G P absent v.val v.property
    have total := degree_split P v.val
    have large := minimum v.val
    change δ-(p+2)/2≤outsideContacts P v.val
    omega
  have largeRoom : Nat.card {v // ¬L v ∧ ¬K v}<2*(δ-(p+2)/2) := by
    rw [Nat.card_eq_fintype_card]
    omega
  obtain ⟨u,v,onLeft,onRight,W,len⟩ := ShortAssignedBridge.find H connected outMin L K
    ⟨a,Or.inr leftA⟩ ⟨b,Or.inl rightB⟩ largeRoom
  have notX (z : Outside P) (right : K z) : x≠z := by
    intro eq
    subst z
    exact ((rightCases x).1 right).elim (missesX 2) (missesX 3)
  have notY (z : Outside P) (left : L z) : z≠y := by
    intro eq
    subst z
    exact ((leftCases y).1 left).elim (missesY 0) (missesY 1)
  have gapOne {u v : Outside P} (different : u≠v) : 1≤H.dist u v := by
    obtain ⟨Q,length⟩ := (connected u v).exists_walk_length_eq_dist
    change Q.length=H.dist u v at length
    by_contra! small
    exact different (Q.eq_of_length_eq_zero (by omega))
  have gapTwo : 2≤H.dist x y := by
    obtain ⟨Q,length⟩ := (connected x y).exists_walk_length_eq_dist
    change Q.length=H.dist x y at length
    have positive := gapOne (fun h=>distinct (congrArg Subtype.val h))
    by_contra! small
    exact noEdge (Q.adj_of_length_eq_one (by omega))
  apply noGrowth
  rcases onLeft with fromX|fromOne <;> rcases onRight with toTwo|toY
  · let U : H.Walk x v := Walk.cons (show H.Adj x u from fromX) W
    apply from_route G P (k:=1) ⟨offset+0,by omega⟩ ⟨offset+2,by omega⟩ rfl U
      (by change W.length+1≤7; omega) (gapOne (notX v (Or.inl toTwo)))
    · exact first
    exact toTwo.symm
  · let U : H.Walk x y := Walk.cons (show H.Adj x u from fromX)
      (W.append (Walk.cons (show H.Adj v y from toY.symm) Walk.nil))
    apply from_route G P (k:=2) ⟨offset+0,by omega⟩ ⟨offset+3,by omega⟩ rfl U
      (by simp only [U,Walk.length_cons,Walk.length_append,Walk.length_nil]; omega) gapTwo
      first last
  · exact from_route G P (k:=0) ⟨offset+1,by omega⟩ ⟨offset+2,by omega⟩ rfl W (by omega)
      (Nat.zero_le _) fromOne toTwo.symm
  · let U : H.Walk u y := W.append (Walk.cons (show H.Adj v y from toY.symm) Walk.nil)
    exact from_route G P (k:=1) ⟨offset+1,by omega⟩ ⟨offset+3,by omega⟩ rfl U
      (by simp only [U,Walk.length_cons,Walk.length_append,Walk.length_nil]; omega)
      (gapOne (notY u (Or.inr fromOne))) fromOne last

#print axioms linked
end Erdos556External.C24ShortWindowBridge
