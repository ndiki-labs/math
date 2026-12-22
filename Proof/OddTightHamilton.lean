module
import all Erdos556External.EdgeDeficitBudget
import all Erdos556External.ExteriorBlockReduction
import all Erdos556External.SelectedDegreeBudget
import all Erdos556External.HamiltonConnectedClosure
import all Erdos556External.ActualCoreComponents
import all Erdos556External.InitialHereditaryCore
namespace Erdos556External.OddTightHamilton
open Erdos556 RamseyC9 EdgeDeficitBudget
open HamiltonConnectedClosure HamiltonConnectedOre
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u
open SimpleGraph in
private theorem restore {m : Nat} (lo : 7≤m) {T : Type u} [Fintype T] (G : SimpleGraph T) {u v : T}
    (unequal : u≠v)
    (weight : (2*m+1)≤G.degree u+G.degree v)
    (f : Fin (2*m+1) ≃ T)
    (along : ∀ i,((closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) G unequal).Adj
      (f i) (f (Erdos556.next i))) :
    ∃ g : Fin (2*m+1) ≃ T, ∀ i,G.Adj (g i) (g (Erdos556.next i)) := by
  classical
  by_cases whole : ∀ i,G.Adj (f i) (f (Erdos556.next i))
  · exact ⟨f,whole⟩
  push Not at whole
  obtain ⟨i,h⟩ := whole
  have bad (j : Fin (2*m+1)) (missing : ¬G.Adj (f j) (f (Erdos556.next j))) :
      (f j=u ∧ f (Erdos556.next j)=v) ∨ (f j=v ∧ f (Erdos556.next j)=u) := by
    have a := along j
    change G.Adj (f j) (f (Erdos556.next j)) ∨ _ at a
    exact a.resolve_left missing
  have plus (a : Fin (2*m+1)) : Erdos556.next a=a+1 := by
    apply Fin.ext
    change (a.val+1)%(2*m+1)=_
    rw [Fin.val_add]
    have one : (1 : Fin (2*m+1)).val=1 := Nat.mod_eq_of_lt (show 1<2*m+1 by omega)
    rw [one]
  have diff : ∀ a b : Fin (2*m+1), a=Erdos556.next b → Erdos556.next a≠b := by
    intro a b h back
    rw [h,plus,plus,add_assoc] at back
    have e : (1 : Fin (2*m+1))+1=0 := add_left_cancel (back.trans (add_zero b).symm)
    have v := congrArg Fin.val e
    rw [Fin.val_add,Fin.val_zero] at v
    have one : (1 : Fin (2*m+1)).val=1 := Nat.mod_eq_of_lt (show 1<2*m+1 by omega)
    rw [one,Nat.mod_eq_of_lt (by omega)] at v
    omega
  have only (j : Fin (2*m+1)) (other : j≠i) : G.Adj (f j) (f (Erdos556.next j)) := by
    by_contra missing
    rcases bad j missing with ⟨a,b⟩|⟨a,b⟩ <;> rcases bad i h with ⟨c,d⟩|⟨c,d⟩
    · exact other (f.injective (a.trans c.symm))
    · exact diff _ _ (f.injective (a.trans d.symm)) (f.injective (b.trans c.symm))
    · exact diff _ _ (f.injective (a.trans d.symm)) (f.injective (b.trans c.symm))
    exact other (f.injective (a.trans c.symm))
  let g := (Equiv.addRight (Erdos556.next i)).trans f
  let H : Graph (2*m+1) := ⟨fun x y=>G.Adj (g x) (g y),fun e=>e.symm,fun _=>G.irrefl⟩
  have steps : ∀ i : Fin (2*m+1), ∀ j : Fin (2*m), j.castSucc+Erdos556.next i≠i ∧
      Erdos556.next (j.castSucc+Erdos556.next i)=j.succ+Erdos556.next i := by
    intro a j
    have step : j.castSucc+1=j.succ := by
      apply Fin.ext
      have one : (1 : Fin (2*m+1)).val=1 := Nat.mod_eq_of_lt (show 1<2*m+1 by omega)
      rw [Fin.val_add,one,Fin.val_castSucc,Fin.val_succ,Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro h
      rw [plus,←add_assoc,add_right_comm,step] at h
      have e : j.succ=0 := add_right_cancel (h.trans (zero_add a).symm)
      have v := congrArg Fin.val e
      rw [Fin.val_zero,Fin.val_succ] at v
      omega
    rw [plus,add_right_comm,step]
  let p : H.SimplePath (2*m) 0 (Fin.last (2*m)) := {
    vertex := id
    injective := Function.injective_id
    first := rfl
    last := rfl
    consecutive := fun j=>by
      change G.Adj (f (j.castSucc+Erdos556.next i)) (f (j.succ+Erdos556.next i))
      rw [←(steps i j).2]
      exact only _ (steps i j).1 }
  have order : p.vertexList=List.finRange (2*m+1) := by
    change (List.finRange (2*m+1)).map id=_
    rw [List.map_id]
  have degree (j : Fin (2*m+1)) : G.degree (g j)≤H.degreeIn p.vertexList j := by
    rw [order,←G.card_neighborFinset_eq_degree]
    have equi := (List.nodup_finRange (2*m+1)).card_eq_countP (P:=H.Adj j)
    refine le_trans ?_ equi.le
    apply Finset.card_le_card_of_injOn g.symm
    · intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨List.mem_toFinset.mpr (List.mem_finRange _),?_⟩
      change G.Adj (g j) (g (g.symm x))
      rw [g.apply_symm_apply]
      exact (G.mem_neighborFinset _ _).mp hx
    exact g.symm.injective.injOn
  have plenty : (2*m+1)≤G.degree (g 0)+G.degree (g (Fin.last (2*m))) := by
    change (2*m+1)≤G.degree (f (0+Erdos556.next i))+G.degree (f (Fin.last (2*m)+Erdos556.next i))
    have eq : ∀ i : Fin (2*m+1), Fin.last (2*m)+Erdos556.next i=i := by
      intro a
      have one : (1 : Fin (2*m+1)).val=1 := Nat.mod_eq_of_lt (show 1<2*m+1 by omega)
      have wrap : Fin.last (2*m)+1=0 := by
        apply Fin.ext
        rw [Fin.val_add,one,Fin.val_last,Fin.val_zero,Nat.mod_self]
      rw [plus,←add_assoc,add_right_comm,wrap,zero_add]
    rw [zero_add,eq]
    rcases bad i h with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b,Nat.add_comm (G.degree v) (G.degree u)]
      exact weight
    rw [a,b]
    exact weight
  obtain ⟨r,inj,cycle,_⟩ := H.cycle_embedding_of_path_endpoint_degree_sum_gt p
    (plenty.trans (Nat.add_le_add (degree 0) (degree (Fin.last (2*m)))))
  let perm : Fin (2*m+1) ≃ Fin (2*m+1) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  exact ⟨perm.trans g,cycle⟩

open SimpleGraph in
private theorem whole {m : Nat} (lo : 7≤m) {T : Type u} [Fintype T] (G : SimpleGraph T)
    (good : Finset T) (size : Fintype.card T=(2*m+1)) (many : Fintype.card T≤good.card+(m-1))
    (minDegree : ∀ x,m≤G.degree x)
    (high : ∀ x∈good,(m+1)≤G.degree x) :
    ∃ f : Fin (2*m+1) ≃ T, ∀ i,G.Adj (f i) (f (Erdos556.next i)) := by
  classical
  have room : 2≤Fintype.card T := by omega
  have admissible (H : SimpleGraph T) (inside : G≤H)
      (someMissing : ¬∀ u v : T,u≠v → H.Adj u v) :
      ∃ u v : T,u≠v ∧ ¬H.Adj u v ∧ (2*m+1)≤H.degree u+H.degree v := by
    have minH (x : T) : m≤H.degree x := (minDegree x).trans (G.degree_le_of_le inside)
    by_cases clique : ∀ x∈good,∀ y∈good,x≠y → H.Adj x y
    swap
    · push Not at clique
      obtain ⟨x,hx,y,hy,different,missing⟩ := clique
      have xle : G.degree x≤H.degree x := G.degree_le_of_le inside
      have yle : G.degree y≤H.degree y := G.degree_le_of_le inside
      have xa := Nat.mul_le_mul_left 2 xle
      have ya := Nat.mul_le_mul_left 2 yle
      have gx := high x hx
      have gy := high y hy
      exact ⟨x,y,different,missing,by omega⟩
    by_cases joined : ∀ x∈good,∀ y : T,y∉good → H.Adj x y
    swap
    · push Not at joined
      obtain ⟨x,hx,y,hy,noEdge⟩ := joined
      have broad : good.erase x ⊆ H.neighborFinset x := by
        intro z hz
        have mem := Finset.mem_erase.mp hz
        exact (H.mem_neighborFinset _ _).mpr (clique x hx z mem.2 mem.1.symm)
      have count := Finset.card_le_card broad
      rw [Finset.card_erase_of_mem hx,card_neighborFinset_eq_degree] at count
      have floor := minH y
      exact ⟨x,y,fun same=>hy (same ▸ hx),noEdge,by omega⟩
    push Not at someMissing
    obtain ⟨x,y,different,absent⟩ := someMissing
    have outsideX : x∉good := by
      intro hx
      by_cases hy : y∈good
      · exact absent (clique x hx y hy different)
      exact absent (joined x hx y hy)
    have outsideY : y∉good := fun hy=>absent (joined y hy x outsideX).symm
    have stock {v : T} (out : v∉good) : good.card≤H.degree v := by
      rw [←card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun z hz=>(H.mem_neighborFinset _ _).mpr (joined z hz v out).symm)
    have gx := stock outsideX
    have gy := stock outsideY
    exact ⟨x,y,different,absent,by omega⟩
  let capacity := (⊤ : SimpleGraph T).edgeFinset.card
  have descend : ∀ k,∀ H : SimpleGraph T,G≤H → capacity-H.edgeFinset.card=k →
      ∃ f : Fin (2*m+1) ≃ T, ∀ i,H.Adj (f i) (f (Erdos556.next i)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H covered missingCount
      by_cases complete : ∀ u v : T,u≠v → H.Adj u v
      · let f := (Fintype.equivFinOfCardEq size).symm
        have neq : ∀ i : Fin (2*m+1),i≠Erdos556.next i := by
          intro i h
          have k := congrArg Fin.val h
          change i.val=(i.val+1)%(2*m+1) at k
          by_cases last : i.val=2*m
          · rw [last,Nat.mod_self] at k
            omega
          rw [Nat.mod_eq_of_lt (by omega)] at k
          omega
        exact ⟨f,fun i=>complete _ _ (fun e=>neq i (f.injective e))⟩
      obtain ⟨u,v,unequal,missing,sum⟩ := admissible H covered complete
      let J := (closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) H unequal
      have extendsGraph : H≤J := fun _ _ edge=>Or.inl edge
      have newEdge : J.Adj u v := Or.inr (Or.inl ⟨rfl,rfl⟩)
      have strictly : H<J := lt_of_le_not_ge extendsGraph (fun reverse=>missing (reverse newEdge))
      have grew := Finset.card_lt_card (edgeFinset_strict_mono strictly)
      have cap : J.edgeFinset.card≤capacity := Finset.card_le_card (edgeFinset_mono le_top)
      have smaller : capacity-J.edgeFinset.card<k := by omega
      obtain ⟨f,path⟩ := ih (capacity-J.edgeFinset.card) smaller J (covered.trans extendsGraph) rfl
      exact restore lo H unequal sum f path
  exact descend (capacity-G.edgeFinset.card) G (le_refl _) rfl


variable {m : Nat}
abbrev V (m : Nat) := Fin (8*m+1)

private theorem classify (M : Graph (8*m+1)) (T : Finset (V m)) (lo : 7≤m) (cost : M.edgeCountIn T.toList<Nat.choose (m+1) 2) :
    (T.filter fun v=>m≤M.degreeIn T.toList v).card≤(m-1) := by
  let D := T.filter fun v=>m≤M.degreeIn T.toList v
  have pay (X : Finset (V m)) (sub : X⊆T) :
      (∑ x∈X,M.degreeIn T.toList x)≤M.edgeCountIn T.toList+Nat.choose X.card 2 := by
    have actual := SelectedDegreeBudget.list_rows M T.toList X.toList T.nodup_toList X.nodup_toList
      (fun _ h=>Finset.mem_toList.mpr (sub (Finset.mem_toList.mp h)))
    rw [←List.sum_toFinset _ X.nodup_toList,Finset.toList_toFinset,Finset.length_toList] at actual
    exact actual
  have sum (X : Finset (V m)) (sub : X⊆D) : X.card*m≤∑ x∈X,M.degreeIn T.toList x := by
    have lower : (∑ _∈X,m)≤∑ x∈X,M.degreeIn T.toList x :=
      Finset.sum_le_sum (fun _ h=>(Finset.mem_filter.mp (sub h)).2)
    simpa only [Finset.sum_const,smul_eq_mul] using lower
  have right : D⊆T := Finset.filter_subset _ _
  have few : D.card≤(m-1) := by
    by_contra! many
    obtain ⟨X,sub,k⟩ := Finset.exists_subset_card_eq (show m≤D.card by omega)
    have limit := (sum _ sub).trans (pay _ (sub.trans right))
    rw [k] at limit
    have e := InitialHereditaryCore.choose_twice m
    have sq : m*m = m*(m-1)+m := by
      calc
        _ = m*(m-1+1) := by rw [show m-1+1=m by omega]
        _ = _ := by ring
    rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1=2 by rfl] at cost
    omega
  exact few


theorem hamilton (lo : 7≤m) {G : Graph (8*m+1)} (free : ¬ExteriorBlockReduction.ContainsExact G (2*m+1))
    (U : Finset (V m)) (size : U.card=(2*m+1))
    (least : ∀ x∈U,m≤G.degreeIn U.toList x)
    (dense : Nat.choose (2*m+1) 2-Nat.choose (m+1) 2<G.edgeCountIn U.toList) : False := by
  classical
  let M := missing G
  have budget := edges_partition G U.toList U.nodup_toList
  rw [Finset.length_toList,size] at budget
  change G.edgeCountIn U.toList+M.edgeCountIn U.toList=Nat.choose (2*m+1) 2 at budget
  have few := classify M U lo (by omega)
  let T := ↥{v : (V m) | v∈U.toList}
  let H : SimpleGraph T := (InitialCoreConnectivity.actualGraph G).induce {v | v∈U.toList}
  let bad (x : (V m)) : Prop := m≤M.degreeIn U.toList x
  let good := (Finset.univ : Finset T).filter fun x=>¬bad x.val
  have card : Fintype.card T=(2*m+1) := by
    have same : Fintype.card T=Fintype.card {v : (V m) // v∈U.toList} :=
      Fintype.card_congr (Equiv.refl _)
    rw [same,ActualCoreComponents.family_order _ U.nodup_toList,Finset.length_toList,size]
  have inU (v : T) : v.val∈U := Finset.mem_toList.mp v.property
  have total (v : T) : H.degree v+M.degreeIn U.toList v.val=(2*m) := by
    have deg : TwoPathExtension.degree H.Adj v=G.degreeIn U.toList v.val :=
      ActualCoreComponents.family_degree G _ U.nodup_toList v
    have actual : H.degree v=G.degreeIn U.toList v.val := by
      rw [←deg,TwoPathExtension.degree]
      exact (H.card_neighborSet_eq_degree v).symm.trans (Fintype.card_congr (Equiv.refl _))
    have all := degrees_partition G U.toList v.val
    have trimmed : U.toList.toFinset.filter (fun y=>v.val≠y)=U.erase v.val := by
      ext w
      simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_toList,Finset.mem_erase]
      exact ⟨fun h=>⟨h.2.symm,h.1⟩,fun h=>⟨h.2,h.1.symm⟩⟩
    rw [←U.nodup_toList.card_eq_countP (P:=fun y=>v.val≠y),trimmed,
      Finset.card_erase_of_mem (inU v),size] at all
    rw [actual]
    exact all
  have bound : Fintype.card T≤good.card+(m-1) := by
    have split := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset T))
      (fun v=>bad v.val)
    rw [Finset.card_univ] at split
    have sub : (Finset.univ.filter fun v : T=>bad v.val).card≤(U.filter bad).card :=
      Finset.card_le_card_of_injOn (fun v=>v.val)
        (fun v h=>Finset.mem_filter.mpr ⟨inU v,(Finset.mem_filter.mp h).2⟩)
        (fun _ _ _ _ h=>Subtype.ext h)
    change (U.filter bad).card≤(m-1) at few
    unfold good
    omega

  have loDeg (v : T) : m≤H.degree v := by
    have deg : TwoPathExtension.degree H.Adj v=G.degreeIn U.toList v.val :=
      ActualCoreComponents.family_degree G _ U.nodup_toList v
    have actual : H.degree v=G.degreeIn U.toList v.val := by
      rw [←deg,TwoPathExtension.degree]
      exact (H.card_neighborSet_eq_degree v).symm.trans (Fintype.card_congr (Equiv.refl _))
    rw [actual]
    exact least _ (inU v)
  have hi (v : T) (h : v∈good) : (m+1)≤H.degree v := by
    have f := total v
    have g : ¬m≤M.degreeIn U.toList v.val := (Finset.mem_filter.mp h).2
    omega
  obtain ⟨f,edges⟩ := whole lo H good card bound loDeg hi
  apply free
  exact ⟨fun i=>(f i).val, fun _ _ h=>f.injective (Subtype.ext h),edges⟩

#print axioms hamilton
end Erdos556External.OddTightHamilton
