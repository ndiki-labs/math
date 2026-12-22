module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r17 : Rule 7 := ⟨1,1985229328,4,25923,3,6,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31516213776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready17 : r17.valid (C28ChordBounds.chord 10141436916173501534836581728258)=true :=
  C28LongCover.complete r17 (C28ChordBounds.chord 10141436916173501534836581728258) (by decide +kernel) (C28LongCover.check_sound r17 (by decide +kernel))
theorem value17 : Target.{u} 7 10141436916173501535386337542182 10141436916173501535386345930854 :=
  C28LongNumeric.leaf r17 (by decide) (by decide) ready17 (by decide +kernel) (by decide +kernel)
theorem value37 : Target.{u} 7 10141436916173501534836581728422 10141436916173501534836590117094 :=
  C28LongNumeric.leaf r17 (by decide) (by decide) ready17 (by decide +kernel) (by decide +kernel)
theorem value47 : Target.{u} 7 10141436916173501535386337542278 10141436916173501535386345930950 :=
  C28LongNumeric.leaf r17 (by decide) (by decide) ready17 (by decide +kernel) (by decide +kernel)
theorem value54 : Target.{u} 7 10141436916173501535386337542306 10141436916173501535386345930978 :=
  C28LongNumeric.leaf r17 (by decide) (by decide) ready17 (by decide +kernel) (by decide +kernel)
theorem value93 : Target.{u} 7 10141436916173501534974020681862 10141436916173501534974029070534 :=
  C28LongNumeric.leaf r17 (by decide) (by decide) ready17 (by decide +kernel) (by decide +kernel)
theorem value121 : Target.{u} 7 10141436916173501535523776495622 10141436916173501535523784884294 :=
  C28LongNumeric.leaf r17 (by decide) (by decide) ready17 (by decide +kernel) (by decide +kernel)
theorem value150 : Target.{u} 7 10141436916173501535523776495746 10141436916173501535523784884418 :=
  C28LongNumeric.leaf r17 (by decide) (by decide) ready17 (by decide +kernel) (by decide +kernel)
theorem value159 : Target.{u} 7 10141436916173501535523776495750 10141436916173501535523784884422 :=
  C28LongNumeric.leaf r17 (by decide) (by decide) ready17 (by decide +kernel) (by decide +kernel)
private def r18 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(0,4),1985167888,0,3⟩],[]⟩]⟩
private theorem ready18 : r18.valid (C28ChordBounds.chord 10141282173668599869501474078722)=true :=
  C28LongCover.complete r18 (C28ChordBounds.chord 10141282173668599869501474078722) (by decide +kernel) (C28LongCover.check_sound r18 (by decide +kernel))
theorem value18 : Target.{u} 7 10141436916173510542585592283174 10141436916173510542585600671846 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value26 : Target.{u} 7 10141282173668599869501474078850 10141436917354102162753256161478 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value38 : Target.{u} 7 10141436916173510542035836469414 10141436916173510542035844858086 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value48 : Target.{u} 7 10141436916173510542585592283270 10141436916173510542585600671942 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value55 : Target.{u} 7 10141436916173510542585592283298 10141436916173510542585600671970 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value60 : Target.{u} 7 10141282173668599870051229892774 10141436916173510542585600671974 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value86 : Target.{u} 7 10141436916173510542173275422758 10141436916173510542173283811430 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value94 : Target.{u} 7 10141436916173510542173275422854 10141436916173510542173283811526 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value101 : Target.{u} 7 10141436916173510542173275422882 10141436916173510542173283811554 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value104 : Target.{u} 7 10141282173668599869638913032358 10141282173668599869638921421030 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value110 : Target.{u} 7 10141436916173510542173275422886 10141436916173510542173283811558 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value122 : Target.{u} 7 10141436916173510542723031236614 10141436916173510542723039625286 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value129 : Target.{u} 7 10141436916173510542723031236642 10141436916173510542723039625314 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value132 : Target.{u} 7 10141282173668599870188668846118 10141282173668599870188677234790 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value140 : Target.{u} 7 10141436916173510542723031236646 10141436916173510542723039625318 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value151 : Target.{u} 7 10141436916173510542723031236738 10141436916173510542723039625410 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value154 : Target.{u} 7 10141282173668599870188668846214 10141282173668599870188677234886 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value160 : Target.{u} 7 10141436916173510542723031236742 10141436916173510542723039625414 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value168 : Target.{u} 7 10141282173668599870188668846242 10141282173668599870188677234914 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value175 : Target.{u} 7 10141436916173510542723031236770 10141436916173510542723039625442 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value182 : Target.{u} 7 10141282173668599870188668846246 10141282173668599870188677234918 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
theorem value190 : Target.{u} 7 10141436916173510542723031236774 10141436916173510542723039625446 :=
  C28LongNumeric.leaf r18 (by decide) (by decide) ready18 (by decide +kernel) (by decide +kernel)
private def r20 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),30627022176⟩,⟨(1,5),31191041376⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,4),(2,5),2,508301625360⟩,⟨(1,4),(3,5),2,500382799200⟩,⟨(2,5),(3,5),1,31198642704⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready20 : r20.valid (C28ChordBounds.chord 10141282176029774104218078281794)=true :=
  C28LongCover.complete r20 (C28ChordBounds.chord 10141282176029774104218078281794) (by decide +kernel) (C28LongCover.check_sound r20 (by decide +kernel))
theorem value20 : Target.{u} 7 10141282176029774104218078281826 10141436918534684776821168537702 :=
  C28LongNumeric.leaf r20 (by decide) (by decide) ready20 (by decide +kernel) (by decide +kernel)
theorem value50 : Target.{u} 7 10141282176029774104218078281922 10141436918534684776821168537798 :=
  C28LongNumeric.leaf r20 (by decide) (by decide) ready20 (by decide +kernel) (by decide +kernel)
theorem value64 : Target.{u} 7 10141282176029774104218078281954 10141436918534684776821168537830 :=
  C28LongNumeric.leaf r20 (by decide) (by decide) ready20 (by decide +kernel) (by decide +kernel)
private def r21 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31814136336⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(1,3),(1,4),1,30660465744⟩]⟩]⟩
private theorem ready21 : r21.valid (C28ChordBounds.chord 10141282176029783111417333022754)=true :=
  C28LongCover.complete r21 (C28ChordBounds.chord 10141282176029783111417333022754) (by decide +kernel) (C28LongCover.check_sound r21 (by decide +kernel))
theorem value21 : Target.{u} 7 10141282176029783111417333022754 10141436918534693784020423278694 :=
  C28LongNumeric.leaf r21 (by decide) (by decide) ready21 (by decide +kernel) (by decide +kernel)
theorem value65 : Target.{u} 7 10141282176029783111417333022882 10141436918534693784020423278822 :=
  C28LongNumeric.leaf r21 (by decide) (by decide) ready21 (by decide +kernel) (by decide +kernel)
private def r22 : Rule 7 := ⟨1,1985229328,5,406032,0,6,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,6),30621849216⟩,⟨(1,2),31763671056⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,6),30742496016⟩],[⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready22 : r22.valid (C28ChordBounds.chord 10141282173668590862783256199170)=true :=
  C28LongCover.complete r22 (C28ChordBounds.chord 10141282173668590862783256199170) (by decide +kernel) (C28LongCover.check_sound r22 (by decide +kernel))
theorem value22 : Target.{u} 7 10141282173668590862783256199170 10141436918534693784020423802982 :=
  C28LongNumeric.leaf r22 (by decide) (by decide) ready22 (by decide +kernel) (by decide +kernel)
theorem value66 : Target.{u} 7 10141282173668590862783256199298 10141436918534693784020423803110 :=
  C28LongNumeric.leaf r22 (by decide) (by decide) ready22 (by decide +kernel) (by decide +kernel)
private def r23 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,5),30656583696⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩]⟩
private theorem ready23 : r23.valid (C28ChordBounds.chord 10141282174849182483500666978306)=true :=
  C28LongCover.complete r23 (C28ChordBounds.chord 10141282174849182483500666978306) (by decide +kernel) (C28LongCover.check_sound r23 (by decide +kernel))
theorem value23 : Target.{u} 7 10141282174849182483500666978306 10141436919715285404737835106406 :=
  C28LongNumeric.leaf r23 (by decide) (by decide) ready23 (by decide +kernel) (by decide +kernel)
theorem value67 : Target.{u} 7 10141282174849182483500666978434 10141436919715285404737835106534 :=
  C28LongNumeric.leaf r23 (by decide) (by decide) ready23 (by decide +kernel) (by decide +kernel)
private def r25 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready25 : r25.valid (C28ChordBounds.chord 10141282173668590862302219337730)=true :=
  C28LongCover.complete r25 (C28ChordBounds.chord 10141282173668590862302219337730) (by decide +kernel) (C28LongCover.check_sound r25 (by decide +kernel))
theorem value25 : Target.{u} 7 10141282173668590862302219337858 10141436917354093155554001420486 :=
  C28LongNumeric.leaf r25 (by decide) (by decide) ready25 (by decide +kernel) (by decide +kernel)
private def r28 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993376⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,5),1985229088,2,5⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready28 : r28.valid (C28ChordBounds.chord 10141282173668590862233500385286)=true :=
  C28LongCover.complete r28 (C28ChordBounds.chord 10141282173668590862233500385286) (by decide +kernel) (C28LongCover.check_sound r28 (by decide +kernel))
theorem value28 : Target.{u} 7 10141282173668590862233500385414 10141436917354102162684537209030 :=
  C28LongNumeric.leaf r28 (by decide) (by decide) ready28 (by decide +kernel) (by decide +kernel)
theorem value323 : Target.{u} 7 10141282173668590862233500385294 10141436916173528556365632241870 :=
  C28LongNumeric.leaf r28 (by decide) (by decide) ready28 (by decide +kernel) (by decide +kernel)
private def r31 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31194513936⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,5),(3,5),1,31198642704⟩]⟩]⟩
private theorem ready31 : r31.valid (C28ChordBounds.chord 10141282176029783110867577208834)=true :=
  C28LongCover.complete r31 (C28ChordBounds.chord 10141282176029783110867577208834) (by decide +kernel) (C28LongCover.check_sound r31 (by decide +kernel))
theorem value31 : Target.{u} 7 10141282176029783110867577208962 10141436919715285404188078768262 :=
  C28LongNumeric.leaf r31 (by decide) (by decide) ready31 (by decide +kernel) (by decide +kernel)
private def r35 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready35 : r35.valid (C28ChordBounds.chord 10141282173668590862233499861030)=true :=
  C28LongCover.complete r35 (C28ChordBounds.chord 10141282173668590862233499861030) (by decide +kernel) (C28LongCover.check_sound r35 (by decide +kernel))
theorem value35 : Target.{u} 7 10141282173668590862233499861158 10141282173668599869501482467558 :=
  C28LongNumeric.leaf r35 (by decide) (by decide) ready35 (by decide +kernel) (by decide +kernel)
private def r36 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready36 : r36.valid (C28ChordBounds.chord 10141436916173501534767862251558)=true :=
  C28LongCover.complete r36 (C28ChordBounds.chord 10141436916173501534767862251558) (by decide +kernel) (C28LongCover.check_sound r36 (by decide +kernel))
theorem value36 : Target.{u} 7 10141436916173501534767862251686 10141436916173510541967125381350 :=
  C28LongNumeric.leaf r36 (by decide) (by decide) ready36 (by decide +kernel) (by decide +kernel)
private def r53 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready53 : r53.valid (C28ChordBounds.chord 10141436916173501535317618065410)=true :=
  C28LongCover.complete r53 (C28ChordBounds.chord 10141436916173501535317618065410) (by decide +kernel) (C28LongCover.check_sound r53 (by decide +kernel))
theorem value53 : Target.{u} 7 10141436916173501535317618065570 10141436916173510542516881195234 :=
  C28LongNumeric.leaf r53 (by decide) (by decide) ready53 (by decide +kernel) (by decide +kernel)
private def r57 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),30370203216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready57 : r57.valid (C28ChordBounds.chord 10141282173668590862783264063526)=true :=
  C28LongCover.complete r57 (C28ChordBounds.chord 10141282173668590862783264063526) (by decide +kernel) (C28LongCover.check_sound r57 (by decide +kernel))
theorem value57 : Target.{u} 7 10141282173668590862783264063654 10141436916173501535317626454246 :=
  C28LongNumeric.leaf r57 (by decide) (by decide) ready57 (by decide +kernel) (by decide +kernel)
private def r58 : Rule 7 := ⟨1,1985229328,4,25923,3,6,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),30371186256⟩,⟨(4,5),31767933456⟩,⟨(4,6),30370203216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready58 : r58.valid (C28ChordBounds.chord 10141282173668590862302227726370)=true :=
  C28LongCover.complete r58 (C28ChordBounds.chord 10141282173668590862302227726370) (by decide +kernel) (C28LongCover.check_sound r58 (by decide +kernel))
theorem value58 : Target.{u} 7 10141282173668590862851983540390 10141436916173501535386345930982 :=
  C28LongNumeric.leaf r58 (by decide) (by decide) ready58 (by decide +kernel) (by decide +kernel)
private def r59 : Rule 7 := ⟨1,1985229328,4,17185,1,4,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31762710816⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[]⟩
private theorem ready59 : r59.valid (C28ChordBounds.chord 10141282173668599869432754601990)=true :=
  C28LongCover.complete r59 (C28ChordBounds.chord 10141282173668599869432754601990) (by decide +kernel) (C28LongCover.check_sound r59 (by decide +kernel))
theorem value59 : Target.{u} 7 10141282173668599869982510416038 10141436916173510542516881195238 :=
  C28LongNumeric.leaf r59 (by decide) (by decide) ready59 (by decide +kernel) (by decide +kernel)
theorem value241 : Target.{u} 7 10141436916173510542516872806542 10141436916173510542516872806606 :=
  C28LongNumeric.leaf r59 (by decide) (by decide) ready59 (by decide +kernel) (by decide +kernel)
theorem value268 : Target.{u} 7 10141436916173510541967116992558 10141436916173510542104555946222 :=
  C28LongNumeric.leaf r59 (by decide) (by decide) ready59 (by decide +kernel) (by decide +kernel)
theorem value281 : Target.{u} 7 10141282173668599869982510415982 10141282173668599869982510416110 :=
  C28LongNumeric.leaf r59 (by decide) (by decide) ready59 (by decide +kernel) (by decide +kernel)
theorem value302 : Target.{u} 7 10141436916173510542516872806446 10141436916173510542516872806638 :=
  C28LongNumeric.leaf r59 (by decide) (by decide) ready59 (by decide +kernel) (by decide +kernel)
private def r62 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31229227536⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready62 : r62.valid (C28ChordBounds.chord 10141282176029774104286797758466)=true :=
  C28LongCover.complete r62 (C28ChordBounds.chord 10141282176029774104286797758466) (by decide +kernel) (C28LongCover.check_sound r62 (by decide +kernel))
theorem value62 : Target.{u} 7 10141282176029774104286797758626 10141436918534684776821160149158 :=
  C28LongNumeric.leaf r62 (by decide) (by decide) ready62 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
