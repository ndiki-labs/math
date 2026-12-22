module
import all SmallSeedBicycle
namespace Erdos556External.SmallThreeBalls
open SimpleGraph Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents ModerateOddSeed
open TwoPathExtension (Outside degree outsideContacts)
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem stays {V : Type u} (G : SimpleGraph V) (S : V → Prop)
    (step : ∀ a b,S a → G.Adj a b → S b)
    {x y : V} (w : G.Walk x y) (first : S x) : S y := by
  induction w with
  | nil => exact first
  | cons h _ ih => exact ih (step _ _ first h)

theorem nearPair {V : Type u} [Fintype V] {δ k : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (network : ∀ S : Set V,S.ncard<k → (G.induce Sᶜ).Connected)
    (size : Fintype.card V < 3*(δ+1+k)+k) (f : Fin 3 → V) :
    ∃ i j : Fin 3,i≠j ∧ ∃ w : G.Walk (f i) (f j),w.length≤5 := by
  classical
  by_contra! far
  let B (i : Fin 3) (t : Nat) := Finset.univ.filter (fun v=>∃ w : G.Walk (f i) v,w.length≤t)
  have center (i : Fin 3) (t : Nat) : f i∈B i t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,.nil,by simp⟩
  have grow (i j : Fin 3) (ne : i≠j) (t : Nat) (low : 1≤t) (high : t≤2) :
      (B i t).card+k≤(B i (t+1)).card := by
    have sub : B i t⊆B i (t+1) := by
      intro v hv
      obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,by omega⟩
    let D := B i (t+1) \ B i t
    have out : f j∉B i (t+1) := by
      intro mem
      obtain ⟨w,hw⟩ := (Finset.mem_filter.mp mem).2
      have := far i j ne w
      omega
    have enough : k≤D.card := by
      by_contra! few
      let S : Set V := ↑D
      have small : S.ncard<k := by simpa [S] using few
      let H := G.induce Sᶜ
      let x : ↥(Sᶜ) := ⟨f i,fun mem=>(Finset.mem_sdiff.mp mem).2 (center i t)⟩
      let y : ↥(Sᶜ) := ⟨f j,fun mem=>out (Finset.mem_sdiff.mp mem).1⟩
      have step (a b : ↥(Sᶜ)) (inside : a.val∈B i t) (edge : H.Adj a b) : b.val∈B i t := by
        obtain ⟨w,hw⟩ := (Finset.mem_filter.mp inside).2
        have e : G.Adj a.val b.val := edge
        have near : b.val∈B i (t+1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.append (.cons e .nil),?_⟩
          simp only [Walk.length_append,Walk.length_cons,Walk.length_nil]
          omega
        by_contra miss
        exact b.property (Finset.mem_sdiff.mpr ⟨near,miss⟩)
      obtain ⟨w⟩ := (network S small).preconnected x y
      exact out (sub (stays H (fun z=>z.val∈B i t) step w (center i t)))
    have count : D.card=(B i (t+1)).card-(B i t).card := Finset.card_sdiff_of_subset sub
    have := Finset.card_le_card sub
    omega
  have one (i : Fin 3) : δ+1≤(B i 1).card := by
    let N := Finset.univ.filter (fun v=>G.Adj (f i) v)
    have eq : degree G.Adj (f i)=N.card :=
      Fintype.card_of_subtype N (by intro z;simp [N])
    have sub : insert (f i) N⊆B i 1 := by
      intro v mem
      rcases Finset.mem_insert.mp mem with same|link
      · exact same.symm ▸ center i 1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.cons (Finset.mem_filter.mp link).2 .nil,by simp⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [N] : f i∉N),←eq] at bound
    exact (Nat.add_le_add_right (minimum _) _).trans bound
  have separate (i j : Fin 3) (ne : i≠j) (m n : Nat) (sum : m+n≤5) :
      Disjoint (B i m) (B j n) := by
    rw [Finset.disjoint_left]
    intro v left right
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp left).2
    obtain ⟨b,hb⟩ := (Finset.mem_filter.mp right).2
    have h := far i j ne (a.append b.reverse)
    rw [Walk.length_append,Walk.length_reverse] at h
    omega
  have outside : Disjoint (B 0 3) (B 1 2 ∪ B 2 2) :=
    Finset.disjoint_union_right.mpr ⟨separate _ _ (by decide) 3 2 (by decide),
      separate _ _ (by decide) 3 2 (by decide)⟩
  have total := Finset.card_le_univ (B 0 3 ∪ (B 1 2 ∪ B 2 2))
  rw [Finset.card_union_of_disjoint outside,
    Finset.card_union_of_disjoint (separate 1 2 (by decide) 2 2 (by decide))] at total
  have ef := grow 0 1 (by decide) 2 (by decide) (by decide)
  have e0 := grow 0 1 (by decide) 1 (by decide) (by decide)
  have e1 := grow 1 2 (by decide) 1 (by decide) (by decide)
  have e2 := grow 2 0 (by decide) 1 (by decide) (by decide)
  norm_num at ef e0 e1 e2
  have a := one 0
  have b := one 1
  have c := one 2
  omega

#print axioms nearPair

theorem seed {V : Type u} [Fintype V] {δ k : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 6≤δ)
    (network : ∀ S : Set V,S.ncard<k+3 → (G.induce Sᶜ).Connected)
    (size : Fintype.card V-3 < 3*(δ-3+1+k)+k)
    (triangle : Path G.Adj 3) (back : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    ∃ T : OddBase G 1, ∃ p : Nat,p≤7 ∧ Nonempty (Bicycle T p) := by
  classical
  let B : OddBase G 1 := ⟨by decide,by decide,triangle,back,fun _ positive _ _=>positive⟩
  let D:=InitialShortBicycle.baseVertices B
  have count : D.ncard=3 := InitialShortBicycle.baseVertices_card B
  have minOutside (z : ↥(Dᶜ)) : δ-3≤degree (G.induce Dᶜ).Adj z := by
    have old:=minimum z.val
    have lost:=degree_after_deletion G D z
    omega
  have order:=complement_order D
  have robust := CoupledPathComponents.connected_after_deletion G (k:=k) (allowance:=3)
    network D (by omega)
  let N (i : Fin 3) := Finset.univ.filter (fun z : ↥(Dᶜ)=>G.Adj (triangle.vertex i) z.val)
  have large (i : Fin 3) : 3≤(N i).card := by
    let v := triangle.vertex i
    let U := Finset.univ.filter (fun z=>G.Adj v z)
    have sizeU : degree G.Adj v=U.card :=
      Fintype.card_of_subtype U (by intro z; simp [U])
    have lost : D.toFinset.card=3 := by
      have same : (↑D.toFinset : Set V)=D := by ext; simp
      rw [←Set.ncard_coe_finset,same,count]
    let g : ↥(Dᶜ) → V := Subtype.val
    have sub : U⊆D.toFinset ∪ (N i).image g := by
      intro z hz
      by_cases inside : z∈D
      · exact Finset.mem_union_left _ (by simpa)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨z,inside⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩,rfl⟩)
    have room := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have cap := Finset.card_image_le (s:=N i) (f:=g)
    have := minimum v
    omega
  have trim (A : Finset ↥(Dᶜ)) (x : ↥(Dᶜ)) : A.card≤(A.erase x).card+1 := by
    by_cases h : x∈A
    · rw [Finset.card_erase_of_mem h];omega
    rw [Finset.erase_eq_of_notMem h];omega
  obtain ⟨x,x0⟩ := Finset.card_pos.mp (show 0<(N 0).card by have := large 0;omega)
  obtain ⟨y,y1⟩ := Finset.card_pos.mp (show 0<((N 1).erase x).card by
    have := large 1;have := trim (N 1) x;omega)
  obtain ⟨z,z2⟩ := Finset.card_pos.mp (show 0<(((N 2).erase x).erase y).card by
    have := large 2
    have := trim (N 2) x
    have := trim ((N 2).erase x) y
    omega)
  obtain ⟨yx,hy⟩ := Finset.mem_erase.mp y1
  obtain ⟨zy,hz⟩ := Finset.mem_erase.mp z2
  obtain ⟨zx,hz⟩ := Finset.mem_erase.mp hz
  let f : Fin 3 → ↥(Dᶜ) := fun a=>if a=0 then x else if a=1 then y else z
  have injective : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact (yx h).elim | exact (zy h).elim | exact (zx h).elim | exact (yx h.symm).elim | exact (zy h.symm).elim | exact (zx h.symm).elim
  have touches (i : Fin 3) : G.Adj (triangle.vertex i) (f i).val := by
    have m : f i∈N i := by fin_cases i;exact x0;exact hy;exact hz
    exact (Finset.mem_filter.mp m).2
  obtain ⟨i,j,distinct,w,short⟩ := nearPair (G.induce Dᶜ) minOutside robust (by omega) f
  obtain ⟨l,il,jl⟩ := (show ∀ a b : Fin 3,∃ t : Fin 3,a≠t ∧ b≠t by decide) i j
  have clique (a b : Fin 3) (ne : a≠b) : G.Adj (triangle.vertex a) (triangle.vertex b) := by
    have ab : G.Adj (triangle.vertex 0) (triangle.vertex 1) := triangle.step 0
    have bc : G.Adj (triangle.vertex 1) (triangle.vertex 2) := triangle.step 1
    fin_cases a <;> fin_cases b <;> first | exact ab | exact ab.symm | exact bc | exact bc.symm | exact back | exact back.symm | exact (ne rfl).elim
  let perm : Fin 3 → Fin 3 := fun a=>if a=0 then i else if a=1 then j else l
  have injPerm : Function.Injective perm := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact (distinct h).elim | exact (il h).elim | exact (jl h).elim | exact (distinct h.symm).elim | exact (il h.symm).elim | exact (jl h.symm).elim
  let triangle' : Path G.Adj 3 :=
    ⟨fun a=>triangle.vertex (perm a),triangle.injective.comp injPerm,
      fun a=>clique _ _ (injPerm.ne (by intro same;have h := congrArg Fin.val same; simp at h))⟩
  let T : OddBase G 1 := ⟨by decide,by decide,triangle',clique l i il.symm,fun _ positive _ _=>positive⟩
  let u:=triangle.vertex i
  let v:=triangle.vertex j
  have uv : u≠v := triangle.injective.ne distinct
  let xD := f i
  let yD := f j
  have differentD : xD≠yD := injective.ne distinct
  let q := w.bypass.length
  have bound : q≤5 := w.length_bypass_le_length.trans short
  let Q : Path (G.induce Dᶜ).Adj (q+1) := RoutePathTransport.toIndexed w.bypass w.bypass_isPath
  have firstQ : Q.vertex ⟨0,by omega⟩=xD := w.bypass.getVert_zero
  have lastQ : Q.vertex ⟨q,by omega⟩=yD := w.bypass.getVert_length
  have positive:1 ≤ q := by
    by_contra absent
    have index:(⟨0,by omega⟩:Fin (q+1))=⟨q,by omega⟩:=Fin.ext (by omega)
    exact differentD (firstQ.symm.trans ((congrArg Q.vertex index).trans lastQ))
  let pool:List V:=(Finset.univ:Finset ↥(Dᶜ)).toList.map Subtype.val
  have outside:∀z∈pool,z∉D := by
    intro z member
    obtain ⟨w,_,same⟩:=List.mem_map.mp member
    exact same ▸ w.property
  let route:LayerRoutes.Route G.Adj pool q xD.val yD.val :=
    { path:={
        vertex:=fun i=>(Q.vertex i).val
        injective:=by intro i j same;exact Q.injective (Subtype.ext same)
        step:=by intro i;exact Q.step i }
      starts:=congrArg Subtype.val firstQ
      ends:=congrArg Subtype.val lastQ
      inside:=by intro i;exact List.mem_map.mpr ⟨Q.vertex i,by simp,rfl⟩ }
  have uIn:u∈D:=⟨i,rfl⟩
  have vIn:v∈D:=⟨j,rfl⟩
  have uFresh:u∉pool:=fun member=>outside u member uIn
  have vFresh:v∉u::pool := by
    intro member
    rcases List.mem_cons.mp member with same|old
    · exact uv same.symm
    · exact outside v old vIn
  let framed:=(route.prepend u uFresh (touches i)).append v vFresh (touches j).symm
  let B:Bicycle T (q+1+1):=
    { long:=by omega
      standard:=framed.path
      first:=framed.starts
      last:=framed.ends
      clean:=by
        intro i j same
        have member:=framed.inside i
        rw [same] at member
        rcases List.mem_cons.mp member with atV|rest
        · right
          have equal:=T.path.injective (show T.path.vertex j = T.path.vertex ⟨1,by decide⟩ from atV)
          exact congrArg Fin.val equal
        · rcases List.mem_cons.mp rest with atU|old
          · left
            have equal:=T.path.injective (show T.path.vertex j = T.path.vertex ⟨0,by decide⟩ from atU)
            exact congrArg Fin.val equal
          · exact False.elim (outside _ old ⟨perm j,rfl⟩) }
  exact ⟨T,q+1+1,by omega,⟨B⟩⟩


#print axioms seed
end Erdos556External.SmallThreeBalls
