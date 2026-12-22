module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r244 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready244 : r244.valid (C28ChordBounds.chord 10141436916173510542654311759878)=true :=
  C28LongCover.complete r244 (C28ChordBounds.chord 10141436916173510542654311759878) (by decide +kernel) (C28LongCover.check_sound r244 (by decide +kernel))
theorem value244 : Target.{u} 7 10141436916173510542654311759886 10141436916173510542654311759950 :=
  C28LongNumeric.leaf r244 (by decide) (by decide) ready244 (by decide +kernel) (by decide +kernel)
private def r248 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,5),31191041376⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(2,5),1,31768871984⟩,⟨(2,4),(3,5),2,508302754320⟩,⟨(2,5),(3,5),1,31198642704⟩]⟩]⟩
private theorem ready248 : r248.valid (C28ChordBounds.chord 10141282176029774103805761421390)=true :=
  C28LongCover.complete r248 (C28ChordBounds.chord 10141282176029774103805761421390) (by decide +kernel) (C28LongCover.check_sound r248 (by decide +kernel))
theorem value248 : Target.{u} 7 10141436918534684776889879625934 10141436918534684776889879625934 :=
  C28LongNumeric.leaf r248 (by decide) (by decide) ready248 (by decide +kernel) (by decide +kernel)
theorem value267 : Target.{u} 7 10141436918534684776340123812078 10141436918534684776340123812078 :=
  C28LongNumeric.leaf r248 (by decide) (by decide) ready248 (by decide +kernel) (by decide +kernel)
theorem value279 : Target.{u} 7 10141282176029774104355517235438 10141282176029774104355517235438 :=
  C28LongNumeric.leaf r248 (by decide) (by decide) ready248 (by decide +kernel) (by decide +kernel)
theorem value310 : Target.{u} 7 10141436918534684776889879625838 10141436918534693784089134366958 :=
  C28LongNumeric.leaf r248 (by decide) (by decide) ready248 (by decide +kernel) (by decide +kernel)
private def r252 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready252 : r252.valid (C28ChordBounds.chord 10141282173668590862233499861034)=true :=
  C28LongCover.complete r252 (C28ChordBounds.chord 10141282173668590862233499861034) (by decide +kernel) (C28LongCover.check_sound r252 (by decide +kernel))
theorem value252 : Target.{u} 7 10141282173668590862233499861034 10141282176029783111005016162538 :=
  C28LongNumeric.leaf r252 (by decide) (by decide) ready252 (by decide +kernel) (by decide +kernel)
private def r253 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready253 : r253.valid (C28ChordBounds.chord 10141282173668590862233499861038)=true :=
  C28LongCover.complete r253 (C28ChordBounds.chord 10141282173668590862233499861038) (by decide +kernel) (C28LongCover.check_sound r253 (by decide +kernel))
theorem value253 : Target.{u} 7 10141282173668590862233499861038 10141282176029783111005016162414 :=
  C28LongNumeric.leaf r253 (by decide) (by decide) ready253 (by decide +kernel) (by decide +kernel)
theorem value254 : Target.{u} 7 10141282173668590862233499861166 10141282176029783110867577209070 :=
  C28LongNumeric.leaf r253 (by decide) (by decide) ready253 (by decide +kernel) (by decide +kernel)
private def r255 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready255 : r255.valid (C28ChordBounds.chord 10141282173668590862370938814478)=true :=
  C28LongCover.complete r255 (C28ChordBounds.chord 10141282173668590862370938814478) (by decide +kernel) (C28LongCover.check_sound r255 (by decide +kernel))
theorem value255 : Target.{u} 7 10141282173668590862370938814638 10141282176029774103805761421550 :=
  C28LongNumeric.leaf r255 (by decide) (by decide) ready255 (by decide +kernel) (by decide +kernel)
private def r258 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready258 : r258.valid (C28ChordBounds.chord 10141436916173501534767862251562)=true :=
  C28LongCover.complete r258 (C28ChordBounds.chord 10141436916173501534767862251562) (by decide +kernel) (C28LongCover.check_sound r258 (by decide +kernel))
theorem value258 : Target.{u} 7 10141436916173501534767862251562 10141436918534693783539378552938 :=
  C28LongNumeric.leaf r258 (by decide) (by decide) ready258 (by decide +kernel) (by decide +kernel)
theorem value259 : Target.{u} 7 10141436916173501534767862251690 10141436918534693783401939599594 :=
  C28LongNumeric.leaf r258 (by decide) (by decide) ready258 (by decide +kernel) (by decide +kernel)
private def r260 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready260 : r260.valid (C28ChordBounds.chord 10141436916173501534905301205002)=true :=
  C28LongCover.complete r260 (C28ChordBounds.chord 10141436916173501534905301205002) (by decide +kernel) (C28LongCover.check_sound r260 (by decide +kernel))
theorem value260 : Target.{u} 7 10141436916173501534905301205162 10141436918534684776340123812074 :=
  C28LongNumeric.leaf r260 (by decide) (by decide) ready260 (by decide +kernel) (by decide +kernel)
private def r261 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready261 : r261.valid (C28ChordBounds.chord 10141436916173510542104555945994)=true :=
  C28LongCover.complete r261 (C28ChordBounds.chord 10141436916173510542104555945994) (by decide +kernel) (C28LongCover.check_sound r261 (by decide +kernel))
theorem value261 : Target.{u} 7 10141436916173510542104555946154 10141436916173510542104555946218 :=
  C28LongNumeric.leaf r261 (by decide) (by decide) ready261 (by decide +kernel) (by decide +kernel)
private def r263 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready263 : r263.valid (C28ChordBounds.chord 10141436916173501534767862251566)=true :=
  C28LongCover.complete r263 (C28ChordBounds.chord 10141436916173501534767862251566) (by decide +kernel) (C28LongCover.check_sound r263 (by decide +kernel))
theorem value263 : Target.{u} 7 10141436916173501534767862251566 10141436918534684776340123811950 :=
  C28LongNumeric.leaf r263 (by decide) (by decide) ready263 (by decide +kernel) (by decide +kernel)
theorem value264 : Target.{u} 7 10141436916173501534767862251694 10141436918534684776202684858606 :=
  C28LongNumeric.leaf r263 (by decide) (by decide) ready263 (by decide +kernel) (by decide +kernel)
private def r265 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready265 : r265.valid (C28ChordBounds.chord 10141436916173501534905301205006)=true :=
  C28LongCover.complete r265 (C28ChordBounds.chord 10141436916173501534905301205006) (by decide +kernel) (C28LongCover.check_sound r265 (by decide +kernel))
theorem value265 : Target.{u} 7 10141436916173501534905301205166 10141436918534684776340123812014 :=
  C28LongNumeric.leaf r265 (by decide) (by decide) ready265 (by decide +kernel) (by decide +kernel)
theorem value266 : Target.{u} 7 10141436916173501534905301205230 10141436916173501534905301205230 :=
  C28LongNumeric.leaf r265 (by decide) (by decide) ready265 (by decide +kernel) (by decide +kernel)
private def r269 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31762710816⟩,⟨(1,6),31194513696⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready269 : r269.valid (C28ChordBounds.chord 10141436918534693783401939599366)=true :=
  C28LongCover.complete r269 (C28ChordBounds.chord 10141436918534693783401939599366) (by decide +kernel) (C28LongCover.check_sound r269 (by decide +kernel))
theorem value269 : Target.{u} 7 10141436918534693783401939599406 10141436918534693783539378553070 :=
  C28LongNumeric.leaf r269 (by decide) (by decide) ready269 (by decide +kernel) (by decide +kernel)
private def r273 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready273 : r273.valid (C28ChordBounds.chord 10141282173668599870119949369346)=true :=
  C28LongCover.complete r273 (C28ChordBounds.chord 10141282173668599870119949369346) (by decide +kernel) (C28LongCover.check_sound r273 (by decide +kernel))
theorem value273 : Target.{u} 7 10141282173668599870119949369514 10141282173668599870119949369578 :=
  C28LongNumeric.leaf r273 (by decide) (by decide) ready273 (by decide +kernel) (by decide +kernel)
private def r278 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(1,7),32231343456⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(0,3),(4,6),1,31830909824⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready278 : r278.valid (C28ChordBounds.chord 10141282173668590862920694628422)=true :=
  C28LongCover.complete r278 (C28ChordBounds.chord 10141282173668590862920694628422) (by decide +kernel) (C28LongCover.check_sound r278 (by decide +kernel))
theorem value278 : Target.{u} 7 10141282173668590862920694628590 10141282173668590862920694628590 :=
  C28LongNumeric.leaf r278 (by decide) (by decide) ready278 (by decide +kernel) (by decide +kernel)
private def r280 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31762710816⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready280 : r280.valid (C28ChordBounds.chord 10141282173668599869982510415878)=true :=
  C28LongCover.complete r280 (C28ChordBounds.chord 10141282173668599869982510415878) (by decide +kernel) (C28LongCover.check_sound r280 (by decide +kernel))
theorem value280 : Target.{u} 7 10141282173668599869982510415918 10141282173668599870119949369518 :=
  C28LongNumeric.leaf r280 (by decide) (by decide) ready280 (by decide +kernel) (by decide +kernel)
private def r282 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(1,7),32231343456⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready282 : r282.valid (C28ChordBounds.chord 10141282173668599870119949369414)=true :=
  C28LongCover.complete r282 (C28ChordBounds.chord 10141282173668599870119949369414) (by decide +kernel) (C28LongCover.check_sound r282 (by decide +kernel))
theorem value282 : Target.{u} 7 10141282173668599870119949369454 10141282173668599870119949369454 :=
  C28LongNumeric.leaf r282 (by decide) (by decide) ready282 (by decide +kernel) (by decide +kernel)
private def r284 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31762710816⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31814136336⟩],[]⟩
private theorem ready284 : r284.valid (C28ChordBounds.chord 10141282176029783111417333022726)=true :=
  C28LongCover.complete r284 (C28ChordBounds.chord 10141282176029783111417333022726) (by decide +kernel) (C28LongCover.check_sound r284 (by decide +kernel))
theorem value284 : Target.{u} 7 10141282176029783111417333022766 10141282176029783111554771976430 :=
  C28LongNumeric.leaf r284 (by decide) (by decide) ready284 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
