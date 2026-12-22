module
import all Erdos556External.EdgeDeficitBudget
import all Erdos556External.ExteriorBlockReduction
import all Erdos556External.SelectedDegreeBudget
import all Erdos556External.HamiltonConnectedClosure
import all Erdos556External.ActualCoreComponents
namespace Erdos556External.C15Delete
open Erdos556 RamseyC9 EdgeDeficitBudget
open HamiltonConnectedClosure HamiltonConnectedOre
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u
open SimpleGraph in
private theorem whole {T : Type u} [Fintype T] (G : SimpleGraph T)
    (good : Finset T) (size : Fintype.card T=15) (many : Fintype.card T≤good.card+5)
    (minDegree : ∀ x,7≤G.degree x)
    (high : ∀ x∈good,8≤G.degree x) :
    ∃ f : Fin (Fintype.card T) ≃ T, ∀ i,G.Adj (f i) (f (Erdos556.next i)) := by
  classical
  have room : 2≤Fintype.card T := by omega
  have admissible (H : SimpleGraph T) (inside : G≤H)
      (someMissing : ¬∀ u v : T,u≠v → H.Adj u v) :
      ∃ u v : T,u≠v ∧ ¬H.Adj u v ∧ Fintype.card T+1≤H.degree u+H.degree v := by
    have minH (x : T) : 7≤H.degree x := (minDegree x).trans (G.degree_le_of_le inside)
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
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0<good.card by omega)
  have count := minDegree x
  rw [←G.card_neighborFinset_eq_degree] at count
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(G.neighborFinset x).card by omega)
  have edge := (G.mem_neighborFinset _ _).mp hy
  obtain ⟨path⟩ := prescribed G room x y edge.ne admissible
  refine ⟨path.vertex,?_⟩
  intro i
  by_cases close : i.val+1=Fintype.card T
  · have last : i=⟨Fintype.card T-1,by omega⟩ := Fin.ext (by dsimp;omega)
    have first : Erdos556.next i=⟨0,by omega⟩ := by
      apply Fin.ext
      change (i.val+1)%(Fintype.card T)=0
      rw [close,Nat.mod_self]
    rw [first,last,path.ends,path.starts]
    exact edge.symm
  have next : Erdos556.next i=⟨i.val+1,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [next]
  exact path.edge _ _

abbrev V := Fin 57

open SimpleGraph in
private theorem prescribed14 {T : Type u} [Fintype T] (G : SimpleGraph T)
    (good : Finset T) (size : Fintype.card T=14) (k : Nat) (range : k=6 ∨ k=7) (many : Fintype.card T≤good.card+(k-2))
    (minDegree : ∀ x,k≤G.degree x)
    (high : ∀ x∈good,8≤G.degree x) :
    ∀ x y : T, x≠y→Nonempty (HamiltonOrder G x y (by omega)) := by
  classical
  have room : 2≤Fintype.card T := by omega
  have admissible (H : SimpleGraph T) (inside : G≤H)
      (someMissing : ¬∀ u v : T,u≠v → H.Adj u v) :
      ∃ u v : T,u≠v ∧ ¬H.Adj u v ∧ Fintype.card T+1≤H.degree u+H.degree v := by
    have minH (x : T) : k≤H.degree x := (minDegree x).trans (G.degree_le_of_le inside)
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
  exact fun x y ne=>prescribed G room x y ne admissible

private theorem dirac {G : Graph 57} (free : ¬ExteriorBlockReduction.ContainsExact G 15)
    (U : Finset V) (size : U.card=15) (least : ∀ x∈U,8≤G.degreeIn U.toList x) : False := by
  classical
  let T := ↥{v : V | v∈U.toList}
  let H : SimpleGraph T := (InitialCoreConnectivity.actualGraph G).induce {v | v∈U.toList}
  have card : Fintype.card T=15 := by
    have same : Fintype.card T=Fintype.card {v : V // v∈U.toList} :=
      Fintype.card_congr (Equiv.refl _)
    rw [same,ActualCoreComponents.family_order _ U.nodup_toList,Finset.length_toList,size]
  have hi (v : T) : 8≤H.degree v := by
    have deg : TwoPathExtension.degree H.Adj v=G.degreeIn U.toList v.val :=
      ActualCoreComponents.family_degree G _ U.nodup_toList v
    have actual : H.degree v=G.degreeIn U.toList v.val := by
      rw [←deg,TwoPathExtension.degree]
      exact (H.card_neighborSet_eq_degree v).symm.trans (Fintype.card_congr (Equiv.refl _))
    rw [actual]
    exact least _ (Finset.mem_toList.mp v.property)
  obtain ⟨f,edges⟩ := whole H Finset.univ card (by rw [Finset.card_univ];omega)
    (fun x=>(show 7≤8 by decide).trans (hi x)) (fun x _=>hi x)
  apply free
  rw [show 15=Fintype.card T by omega]
  exact ⟨fun i=>(f i).val, fun _ _ h=>f.injective (Subtype.ext h),edges⟩

private theorem degree_card (G : Graph 57) (U : Finset V) (x : V) :
    G.degreeIn U.toList x=(U.filter (G.Adj x)).card := by
  have e := U.nodup_toList.card_eq_countP (P:=G.Adj x)
  rw [Finset.toList_toFinset] at e
  exact e.symm

private theorem peel (G : Graph 57) (U : Finset V) (x : V) (hx : x∈U) :
    G.degreeIn U.toList x+G.edgeCountIn (U.erase x).toList=G.edgeCountIn U.toList := by
  have nd : (x::(U.erase x).toList).Nodup :=
    List.nodup_cons.mpr ⟨by simp,(U.erase x).nodup_toList⟩
  have perm : (x::(U.erase x).toList).Perm U.toList := by
    apply (List.perm_ext_iff_of_nodup nd U.nodup_toList).mpr
    intro y
    by_cases eq : y=x
    · simp [eq,hx]
    simp [eq]
  have same : G.degreeIn U.toList x=G.degreeIn (U.erase x).toList x := by
    rw [degree_card,degree_card]
    congr 1
    ext y
    simp only [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h=>⟨⟨fun e=>G.loopless x (e ▸ h.2),h.1⟩,h.2⟩,fun h=>⟨h.1.2,h.2⟩⟩
  rw [same,←G.edgeCountIn_perm perm]
  simp [Graph.edgeCountIn]

private theorem classify (M : Graph 57) (T : Finset V) (cost : M.edgeCountIn T.toList≤20)
    (cap : ∀ v∈T,M.degreeIn T.toList v≤7) :
    ∃ k : Nat,(k=6 ∨ k=7) ∧ (∀ v∈T,M.degreeIn T.toList v≤13-k) ∧
      (T.filter fun v=>6≤M.degreeIn T.toList v).card≤k-2 := by
  let D := T.filter fun v=>6≤M.degreeIn T.toList v
  have pay (X : Finset V) (sub : X⊆T) :
      (∑ x∈X,M.degreeIn T.toList x)≤20+Nat.choose X.card 2 := by
    have actual := SelectedDegreeBudget.list_rows M T.toList X.toList T.nodup_toList X.nodup_toList
      (fun _ h=>Finset.mem_toList.mpr (sub (Finset.mem_toList.mp h)))
    rw [←List.sum_toFinset _ X.nodup_toList,Finset.toList_toFinset,Finset.length_toList] at actual
    exact actual.trans (Nat.add_le_add cost (Nat.le_refl _))
  have sum (X : Finset V) (sub : X⊆D) : X.card*6≤∑ x∈X,M.degreeIn T.toList x := by
    have lower : (∑ _∈X,6)≤∑ x∈X,M.degreeIn T.toList x :=
      Finset.sum_le_sum (fun _ h=>(Finset.mem_filter.mp (sub h)).2)
    simpa only [Finset.sum_const,smul_eq_mul] using lower
  have right : D⊆T := Finset.filter_subset _ _
  have few : D.card≤5 := by
    by_contra! many
    obtain ⟨X,sub,k⟩ := Finset.exists_subset_card_eq (show 6≤D.card by omega)
    have limit := (sum _ sub).trans (pay _ (sub.trans right))
    rw [k,show Nat.choose 6 2=15 by decide] at limit
    omega
  by_cases small : D.card≤4
  · exact ⟨6,.inl rfl,cap,small⟩
  refine ⟨7,.inr rfl,?_,few⟩
  intro v hv
  by_contra! high
  have mem : v∈D := Finset.mem_filter.mpr ⟨hv,by omega⟩
  have all := pay _ right
  rw [←Finset.add_sum_erase _ _ mem] at all
  have order := (Nat.add_le_add (Nat.le_refl (M.degreeIn T.toList v))
    (sum _ (Finset.erase_subset v D))).trans all
  rw [Finset.card_erase_of_mem mem,show D.card=5 by omega,show Nat.choose 5 2=10 by decide] at order
  omega

private theorem rejoin {G : Graph 57} (free : ¬ExteriorBlockReduction.ContainsExact G 15)
    (U : Finset V) (size : U.card=14) (w : V) (out : w∉U)
    (two : ∃ x∈U,∃ y∈U,x≠y ∧ G.Adj w x ∧ G.Adj w y)
    (k : Nat) (range : k=6 ∨ k=7)
    (least : ∀ v∈U,(missing G).degreeIn U.toList v≤13-k)
    (few : (U.filter fun v=>6≤(missing G).degreeIn U.toList v).card≤k-2) : False := by
  classical
  let M := missing G
  let T := ↥{v : V | v∈U.toList}
  let H : SimpleGraph T := (InitialCoreConnectivity.actualGraph G).induce {v | v∈U.toList}
  let bad (x : V) : Prop := 6≤M.degreeIn U.toList x
  let good := (Finset.univ : Finset T).filter fun x=>¬bad x.val
  have card : Fintype.card T=14 := by
    have same : Fintype.card T=Fintype.card {v : V // v∈U.toList} :=
      Fintype.card_congr (Equiv.refl _)
    rw [same,ActualCoreComponents.family_order _ U.nodup_toList,Finset.length_toList,size]
  have inU (v : T) : v.val∈U := Finset.mem_toList.mp v.property
  have total (v : T) : H.degree v+M.degreeIn U.toList v.val=13 := by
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
  have bound : Fintype.card T≤good.card+(k-2) := by
    have split := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset T))
      (fun v=>bad v.val)
    rw [Finset.card_univ] at split
    have sub : (Finset.univ.filter fun v : T=>bad v.val).card≤(U.filter bad).card :=
      Finset.card_le_card_of_injOn (fun v=>v.val)
        (fun v h=>Finset.mem_filter.mpr ⟨inU v,(Finset.mem_filter.mp h).2⟩)
        (fun _ _ _ _ h=>Subtype.ext h)
    change (U.filter bad).card≤k-2 at few
    unfold good
    omega
  have loDeg (v : T) : k≤H.degree v := by
    have f := total v
    have g : M.degreeIn U.toList v.val≤13-k := least _ (inU v)
    omega
  have hi (v : T) (h : v∈good) : 8≤H.degree v := by
    have f := total v
    have g : ¬6≤M.degreeIn U.toList v.val := (Finset.mem_filter.mp h).2
    omega
  obtain ⟨x,hx,y,hy,diff,wx,wy⟩ := two
  let a : T := ⟨x,Finset.mem_toList.mpr hx⟩
  let b : T := ⟨y,Finset.mem_toList.mpr hy⟩
  obtain ⟨P⟩ := prescribed14 H good card k range bound loDeg hi a b (fun e=>diff (congrArg Subtype.val e))
  let n := Fintype.card T
  let f : Fin (n+1)→V := fun i=>if h : i.val<n then (P.vertex ⟨i.val,h⟩).val else w
  have inside (i : Fin (n+1)) (h : i.val<n) : f i=(P.vertex ⟨i.val,h⟩).val := by simp [f,h]
  have final (i : Fin (n+1)) (h : i.val=n) : f i=w := by simp [f,h]
  have neq (i : Fin n) : (P.vertex i).val≠w := fun e=>out (e ▸ inU (P.vertex i))
  apply free
  rw [show 15=n+1 by unfold n;omega]
  refine ⟨f,?_,?_⟩
  · intro i j e
    by_cases p : i.val<n
    · rw [inside i p] at e
      by_cases q : j.val<n
      · rw [inside j q] at e
        exact Fin.ext (congrArg (fun t : Fin n=>t.val) (P.vertex.injective (Subtype.ext e)))
      rw [final j (by omega)] at e
      exact False.elim (neq _ e)
    rw [final i (by omega)] at e
    by_cases q : j.val<n
    · rw [inside j q] at e
      exact False.elim (neq _ e.symm)
    exact Fin.ext (by omega)
  intro i
  have high : n=14 := card
  by_cases last : i.val=n
  · have next : Erdos556.next i=⟨0,by omega⟩ := by
      apply Fin.ext
      change (i.val+1)%(n+1)=0
      rw [last,Nat.mod_self]
    rw [final i last,next,inside _ (by simp;omega)]
    exact (congrArg Subtype.val P.starts).symm ▸ (show G.Adj w a.val from wx)
  have succ : (Erdos556.next i).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
  rw [inside i (by omega)]
  by_cases close : i.val+1=n
  · rw [final _ (by omega)]
    have eq : (⟨i.val,by omega⟩ : Fin n)=⟨n-1,by omega⟩ := Fin.ext (by dsimp;omega)
    rw [eq]
    exact (congrArg Subtype.val P.ends).symm ▸ (show G.Adj b.val w from G.symmetric wy)
  rw [inside _ (by omega)]
  have eq : (⟨(Erdos556.next i).val,by omega⟩ : Fin n)=⟨i.val+1,by omega⟩ := Fin.ext succ
  rw [eq]
  exact P.edge _ _

theorem hamilton {G : Graph 57} (free : ¬ExteriorBlockReduction.ContainsExact G 15)
    (U : Finset V) (size : U.card=15)
    (least : ∀ x∈U,7≤G.degreeIn U.toList x)
    (dense : 78≤G.edgeCountIn U.toList) : False := by
  by_cases high : ∀ x∈U,8≤G.degreeIn U.toList x
  · exact dirac free U size high
  push Not at high
  obtain ⟨w,hw,low⟩ := high
  let T := U.erase w
  let M := missing G
  have n : T.card=14 := by unfold T;rw [Finset.card_erase_of_mem hw,size]
  have equal : G.degreeIn U.toList w+G.edgeCountIn T.toList=G.edgeCountIn U.toList :=
    peel G U w hw
  have budget := edges_partition G T.toList T.nodup_toList
  rw [Finset.length_toList,n,show Nat.choose 14 2=91 by decide] at budget
  change G.edgeCountIn T.toList+M.edgeCountIn T.toList=91 at budget
  have sub : T⊆U := Finset.erase_subset _ _
  have cap (v : V) (hv : v∈T) : M.degreeIn T.toList v≤7 := by
    have bottom := least _ (sub hv)
    have actual := degrees_partition G U.toList v
    have trimmed : U.toList.toFinset.filter (fun y=>v≠y)=U.erase v := by
      ext y
      simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_toList,Finset.mem_erase]
      exact ⟨fun h=>⟨h.2.symm,h.1⟩,fun h=>⟨h.2,h.1.symm⟩⟩
    rw [←U.nodup_toList.card_eq_countP (P:=fun y=>v≠y),trimmed,Finset.card_erase_of_mem (sub hv),size] at actual
    change G.degreeIn U.toList v+M.degreeIn U.toList v=15-1 at actual
    have mono : M.degreeIn T.toList v≤M.degreeIn U.toList v := by
      rw [degree_card,degree_card]
      exact Finset.card_le_card (Finset.filter_subset_filter _ sub)
    omega
  obtain ⟨k,range,lim,few⟩ := classify M T (by omega) cap
  refine rejoin free T n w (by simp [T]) ?_ k range lim few
  have plenty := least _ hw
  rw [degree_card] at plenty
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1<(U.filter (G.Adj w)).card by omega)
  obtain ⟨u,e⟩ := Finset.mem_filter.mp hx
  obtain ⟨v,d⟩ := Finset.mem_filter.mp hy
  exact ⟨x,Finset.mem_erase.mpr ⟨fun q=>G.loopless _ (q ▸ e),u⟩,
    y,Finset.mem_erase.mpr ⟨fun q=>G.loopless _ (q ▸ d),v⟩,ne,e,d⟩

#print axioms hamilton
end Erdos556External.C15Delete
