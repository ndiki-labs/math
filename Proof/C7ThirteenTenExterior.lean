module
import all C7TenRimPorts

/-! The budget of the three actual vertices outside a longest ten-rim. -/
namespace Erdos556External.C7ThirteenTenExterior

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue C7HamiltonianSmallTables
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev inside (i : Fin 10) : Fin 13 := Fin.castLEEmb (by decide) i

def outside (i : Fin 3) : Fin 13 := ⟨10+i.val,by have := i.isLt;omega⟩

private def liftPair (e : Edge 10) : Edge 13 := (inside e.1,inside e.2)
private def cross (u : Fin 3) (i : Fin 10) : Edge 13 := (inside i,outside u)
private def rim10 := (rim : List (Edge 10)).map liftPair

def clip (G : Graph 13) := G.induced inside

noncomputable def contacts (G : Graph 13) (u : Fin 3) : Finset (Fin 10) := by
  classical
  exact Finset.univ.filter fun i=>EdgePresent G (cross u i)

private theorem rim_edges (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1)) :
    ∀ e∈rim10,EdgePresent G e := by
  intro e h
  obtain ⟨p,loc,rfl⟩ := List.mem_map.mp h
  exact rim_present (clip G) ham p loc

private def grown (a : Fin 10) (u : Fin 3) : Fin 11→Fin 13 :=
  Fin.lastCases (outside u) (fun i : Fin 10=>inside (cycleStep a (i.val+1)))

private def linked (a : Fin 10) (u : Fin 3) : Prop :=
  Function.Injective (grown a u) ∧
    ∀ i,canon (grown a u i) (grown a u (cycleStep i 1))∈cross u a :: cross u (cycleStep a 1) :: rim10

private instance (a : Fin 10) (u : Fin 3) : Decidable (linked a u) := by
  unfold linked Function.Injective
  infer_instance

private theorem grown_checked : ∀ a u,linked a u := by decide +kernel

private theorem canon_correct (G : Graph 13) {x y : Fin 13} (h : EdgePresent G (canon x y)) : G.Adj x y := by
  unfold canon EdgePresent at h
  split at h
  · exact h
  exact G.symmetric h

private def outsidePairs : List (Edge 13) :=
  (edgePairs 3).map (fun p=>(outside p.1,outside p.2))

noncomputable def outsideCount (G : Graph 13) : Nat := by
  classical
  exact outsidePairs.countP (fun e=>decide (EdgePresent G e))

private theorem outsideSize : outsidePairs.length=3 := by decide +kernel

private theorem edge_partition : (edgePairs 13).Perm
    (((edgePairs 10).map liftPair) ++ ((List.finRange 10).map (cross 0)) ++
      ((List.finRange 10).map (cross 1)) ++ ((List.finRange 10).map (cross 2)) ++
      outsidePairs) := by decide +kernel

private theorem counted (G : Graph 13) : G.edgeCount=(clip G).edgeCount+
    (contacts G 0).card+(contacts G 1).card+(contacts G 2).card+
    outsideCount G := by
  classical
  have total := edge_partition.countP_eq (p:=fun e=>decide (EdgePresent G e))
  simp only [List.countP_append,List.countP_map] at total
  have slice (u : Fin 3) : (List.finRange 10).countP (fun e=>decide (EdgePresent G (cross u e)))=
      (contacts G u).card := by
    rw [List.countP_eq_length_filter,
      ←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _))]
    congr
    ext i
    simp [contacts]
  change G.edgeCount=(clip G).edgeCount+
    ((List.finRange 10).countP (fun e=>decide (EdgePresent G (cross 0 e))))+
    ((List.finRange 10).countP (fun e=>decide (EdgePresent G (cross 1 e))))+
    ((List.finRange 10).countP (fun e=>decide (EdgePresent G (cross 2 e))))+
    outsideCount G at total
  simpa only [slice] using total

private def consecutive (a b : Fin 10) : Prop := b=cycleStep a 1 ∨ a=cycleStep b 1
private instance (a b : Fin 10) : Decidable (consecutive a b) := by unfold consecutive;infer_instance
private def adjacentOnRim (L : Word 10) : Bool :=
  L.any (fun a=>L.any (fun b=>decide (consecutive a b)))

private theorem six_forces : ((List.finRange 10).sublistsLen 6).all adjacentOnRim=true :=
  by decide +kernel

private theorem cap_contacts (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (long : ¬G.HasCycleAtLeast 11) (u : Fin 3) : (contacts G u).card≤5 := by
  classical
  by_contra! large
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (show 6≤(contacts G u).card by omega)
  let L := (List.finRange 10).filter fun i=>decide (i∈S)
  have eq : L.toFinset=S := by ext i;simp [L]
  have length : L.length=6 := by
    rw [←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)),eq,size]
  have forced := List.all_eq_true.mp six_forces L (List.mem_sublistsLen.mpr ⟨List.filter_sublist,length⟩)
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp forced
  obtain ⟨b,hb,step⟩ := List.any_eq_true.mp found
  have spoke (i : Fin 10) (mem : i∈L) : EdgePresent G (cross u i) := by
    have h : i∈S := eq ▸ List.mem_toFinset.mpr mem
    exact (Finset.mem_filter.mp (sub h)).2
  have impossible (i : Fin 10) (first : EdgePresent G (cross u i))
      (second : EdgePresent G (cross u (cycleStep i 1))) : False := by
    apply long ⟨11,le_rfl,grown i u,(grown_checked i u).1,?_⟩
    intro j
    apply canon_correct G
    have link := (grown_checked i u).2 j
    rcases List.mem_cons.mp link with h|rest
    · exact h.symm ▸ first
    rcases List.mem_cons.mp rest with h|witness
    · exact h.symm ▸ second
    exact rim_edges G ham _ witness
  have hv : consecutive a b := of_decide_eq_true step
  rcases hv with rfl|rfl
  · exact impossible a (spoke a ha) (spoke _ hb)
  exact impossible b (spoke b hb) (spoke _ ha)

private def outer (u v : Fin 3) : Edge 13 := canon (outside u) (outside v)

private def enclosing (a d : Fin 10) (u v w : Fin 3) : Word 13 :=
  ((List.range (d.val+1)).map (fun k=>inside (cycleStep a k))) ++ [outside w,outside v,outside u]

private def encLabel (a d : Fin 10) (u v w : Fin 3) (i : Fin (d.val+4)) : Fin 13 :=
  (enclosing a d u v w).getD i.val 0

private def encLinks (a d : Fin 10) (u v w : Fin 3) : List (Edge 13) :=
  cross u a :: cross w (cycleStep a d.val) :: outer u v :: outer v w :: rim10

private def encValid (a d : Fin 10) (u v w : Fin 3) : Prop :=
  Function.Injective (encLabel a d u v w) ∧
    ∀ i,canon (encLabel a d u v w i) (encLabel a d u v w (cycleStep i 1))∈encLinks a d u v w

private instance (a d : Fin 10) (u v w : Fin 3) : Decidable (encValid a d u v w) := by
  unfold encValid Function.Injective
  infer_instance

private theorem enc_checked : ∀ (a d : Fin 10) (u v w : Fin 3),
    7≤d.val → u≠v → u≠w → v≠w → encValid a d u v w := by decide +kernel

private def close (a b : Fin 10) : Prop :=
  (∃ d : Fin 10,7≤d.val ∧ cycleStep a d.val=b) ∨
    (∃ d : Fin 10,7≤d.val ∧ cycleStep b d.val=a)

private instance (a b : Fin 10) : Decidable (close a b) := by unfold close;infer_instance

private theorem distant_choices : ∀ a b : Fin 10,a≠b →
    ((Finset.univ : Finset (Fin 10)).filter (fun c=>¬close a c ∧ ¬close b c)).card≤2 :=
  by decide +kernel

private theorem near_blocked (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (long : ¬G.HasCycleAtLeast 11) {u v w : Fin 3}
    (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (firstEdge : G.Adj (outside u) (outside v)) (secondEdge : G.Adj (outside v) (outside w))
    {a b : Fin 10} (ha : a∈contacts G u) (hb : b∈contacts G w) : ¬close a b := by
  classical
  have extend (s d : Fin 10) (x y z : Fin 3)
      (xy : x≠y) (xz : x≠z) (yz : y≠z) (big : 7≤d.val)
      (one : EdgePresent G (cross x s)) (two : EdgePresent G (cross z (cycleStep s d.val)))
      (edgeOne : G.Adj (outside x) (outside y)) (edgeTwo : G.Adj (outside y) (outside z)) : False := by
    have checked := enc_checked s d x y z big xy xz yz
    have present (p q : Fin 3) (h : G.Adj (outside p) (outside q)) : EdgePresent G (outer p q) := by
      unfold outer canon
      split
      · exact h
      exact G.symmetric h
    apply long ⟨d.val+4,by omega,encLabel s d x y z,checked.1,?_⟩
    intro i
    apply canon_correct
    have on := checked.2 i
    simp only [encLinks,List.mem_cons] at on
    rcases on with h|h|h|h|h
    · exact h.symm ▸ one
    · exact h.symm ▸ two
    · exact h.symm ▸ present x y edgeOne
    · exact h.symm ▸ present y z edgeTwo
    exact rim_edges G ham _ h
  have left := (Finset.mem_filter.mp ha).2
  have right := (Finset.mem_filter.mp hb).2
  rintro (⟨d,big,endpoints⟩|⟨d,big,endpoints⟩)
  · exact extend a d u v w uv uw vw big left (endpoints.symm ▸ right) firstEdge secondEdge
  exact extend b d w v u vw.symm uw.symm uv.symm big right (endpoints.symm ▸ left)
    (G.symmetric secondEdge) (G.symmetric firstEdge)

private theorem end_contacts (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (long : ¬G.HasCycleAtLeast 11) {u v w : Fin 3}
    (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (firstEdge : G.Adj (outside u) (outside v)) (secondEdge : G.Adj (outside v) (outside w)) :
    (contacts G u).card≤2 ∨ (contacts G w).card≤2 := by
  by_cases small : (contacts G u).card≤2
  · exact Or.inl small
  refine Or.inr ?_
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(contacts G u).card by omega)
  obtain ⟨b,hb,distinct⟩ := Finset.exists_mem_ne (s:=contacts G u) (a:=a) (by omega)
  apply (Finset.card_le_card ?_).trans (distant_choices a b distinct.symm)
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    near_blocked G ham long uv uw vw firstEdge secondEdge ha hc,
    near_blocked G ham long uv uw vw firstEdge secondEdge hb hc⟩

private theorem exterior_shape (G : Graph 13) : outsideCount G≤1 ∨
    ∃ u v w : Fin 3,u≠v ∧ u≠w ∧ v≠w ∧ G.Adj (outside u) (outside v) ∧
      G.Adj (outside v) (outside w) := by
  classical
  have table : ∀ a b c : Bool,
      (if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)≤(1 : Nat) ∨
      (a=true ∧ b=true) ∨ (a=true ∧ c=true) ∨ (b=true ∧ c=true) := by decide +kernel
  have list : outsidePairs=[(outside 0,outside 1),(outside 0,outside 2),(outside 1,outside 2)] :=
    by decide +kernel
  have same : outsideCount G=
      (if decide (G.Adj (outside 0) (outside 1)) then 1 else 0)+
      (if decide (G.Adj (outside 0) (outside 2)) then 1 else 0)+
      (if decide (G.Adj (outside 1) (outside 2)) then 1 else 0) := by
    unfold outsideCount
    rw [list]
    by_cases h01 : G.Adj (outside 0) (outside 1) <;>
      by_cases h02 : G.Adj (outside 0) (outside 2) <;>
      by_cases h12 : G.Adj (outside 1) (outside 2) <;>
      simp [List.countP_nil,EdgePresent,h01,h02,h12]
  rcases table (decide (G.Adj (outside 0) (outside 1)))
    (decide (G.Adj (outside 0) (outside 2))) (decide (G.Adj (outside 1) (outside 2))) with h|h|h|h
  · exact Or.inl (same ▸ h)
  · exact Or.inr ⟨1,0,2,by decide,by decide,by decide,
      G.symmetric (of_decide_eq_true h.1),of_decide_eq_true h.2⟩
  · exact Or.inr ⟨0,1,2,by decide,by decide,by decide,of_decide_eq_true h.1,of_decide_eq_true h.2⟩
  exact Or.inr ⟨0,2,1,by decide,by decide,by decide,of_decide_eq_true h.1,
    G.symmetric (of_decide_eq_true h.2)⟩

theorem core_floor_along_two (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (long : ¬G.HasCycleAtLeast 11) (dense : 34≤G.edgeCount) {u v w : Fin 3}
    (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (firstEdge : G.Adj (outside u) (outside v)) (secondEdge : G.Adj (outside v) (outside w)) :
    19≤(clip G).edgeCount := by
  have a := cap_contacts G ham long 0
  have b := cap_contacts G ham long 1
  have c := cap_contacts G ham long 2
  have bill := counted G
  have payment : (contacts G 0).card+(contacts G 1).card+(contacts G 2).card≤12 := by
    have small := end_contacts G ham long uv uw vw firstEdge secondEdge
    have names : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide +kernel
    rcases small with small|small
    · rcases names u with rfl|rfl|rfl <;> omega
    rcases names w with rfl|rfl|rfl <;> omega
  have cap : outsideCount G≤3 := List.countP_le_length.trans outsideSize.le
  omega

theorem core_floor (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (long : ¬G.HasCycleAtLeast 11) (dense : 34≤G.edgeCount) : 18≤(clip G).edgeCount := by
  rcases exterior_shape G with thin|⟨u,v,w,uv,uw,vw,firstEdge,secondEdge⟩
  · have a := cap_contacts G ham long 0
    have b := cap_contacts G ham long 1
    have c := cap_contacts G ham long 2
    have bill := counted G
    omega
  exact (core_floor_along_two G ham long dense uv uw vw firstEdge secondEdge).trans' (by decide)

#print axioms core_floor
end Erdos556External.C7ThirteenTenExterior
