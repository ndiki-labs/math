module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 60. -/
namespace Erdos556External.Even47ProfileData60

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<239 then
    if s<119 then
      if s<59 then
        if s<29 then
          if s<14 then
            if s<7 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<5 then
                  3+3*(s-3)
                else
                  10+5*(s-5)
            else
              if s<10 then
                if s<8 then
                  21
                else
                  28+8*(s-8)
              else
                if s<12 then
                  45+10*(s-10)
                else
                  66+12*(s-12)
          else
            if s<21 then
              if s<17 then
                if s<15 then
                  91
                else
                  105+15*(s-15)
              else
                if s<19 then
                  136+17*(s-17)
                else
                  171+19*(s-19)
            else
              if s<25 then
                if s<23 then
                  210+21*(s-21)
                else
                  253+23*(s-23)
              else
                if s<27 then
                  300+25*(s-25)
                else
                  351+27*(s-27)
        else
          if s<44 then
            if s<36 then
              if s<32 then
                if s<30 then
                  406
                else
                  435+30*(s-30)
              else
                if s<34 then
                  496+32*(s-32)
                else
                  561+34*(s-34)
            else
              if s<40 then
                if s<38 then
                  630+36*(s-36)
                else
                  703+38*(s-38)
              else
                if s<42 then
                  780+40*(s-40)
                else
                  861+42*(s-42)
          else
            if s<51 then
              if s<47 then
                if s<45 then
                  946
                else
                  990+45*(s-45)
              else
                if s<49 then
                  1081+47*(s-47)
                else
                  1176+49*(s-49)
            else
              if s<55 then
                if s<53 then
                  1275+51*(s-51)
                else
                  1378+53*(s-53)
              else
                if s<57 then
                  1485+55*(s-55)
                else
                  1596+57*(s-57)
      else
        if s<89 then
          if s<74 then
            if s<66 then
              if s<62 then
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
              else
                if s<64 then
                  1891+62*(s-62)
                else
                  2016+64*(s-64)
            else
              if s<70 then
                if s<68 then
                  2145+66*(s-66)
                else
                  2278+68*(s-68)
              else
                if s<72 then
                  2415+70*(s-70)
                else
                  2556+72*(s-72)
          else
            if s<81 then
              if s<77 then
                if s<75 then
                  2701
                else
                  2775+75*(s-75)
              else
                if s<79 then
                  2926+77*(s-77)
                else
                  3081+79*(s-79)
            else
              if s<85 then
                if s<83 then
                  3240+81*(s-81)
                else
                  3403+83*(s-83)
              else
                if s<87 then
                  3570+85*(s-85)
                else
                  3741+87*(s-87)
        else
          if s<104 then
            if s<96 then
              if s<92 then
                if s<90 then
                  3916
                else
                  4005+90*(s-90)
              else
                if s<94 then
                  4186+92*(s-92)
                else
                  4371+94*(s-94)
            else
              if s<100 then
                if s<98 then
                  4560+96*(s-96)
                else
                  4753+98*(s-98)
              else
                if s<102 then
                  4950+100*(s-100)
                else
                  5151+102*(s-102)
          else
            if s<111 then
              if s<107 then
                if s<105 then
                  5356
                else
                  5460+105*(s-105)
              else
                if s<109 then
                  5671+107*(s-107)
                else
                  5886+109*(s-109)
            else
              if s<115 then
                if s<113 then
                  6105+111*(s-111)
                else
                  6328+113*(s-113)
              else
                if s<117 then
                  6555+115*(s-115)
                else
                  6786+117*(s-117)
    else
      if s<179 then
        if s<149 then
          if s<134 then
            if s<126 then
              if s<122 then
                if s<120 then
                  7021
                else
                  7022+2*(s-120)
              else
                if s<124 then
                  7027+4*(s-122)
                else
                  7036+6*(s-124)
            else
              if s<130 then
                if s<128 then
                  7049+8*(s-126)
                else
                  7066+10*(s-128)
              else
                if s<132 then
                  7087+12*(s-130)
                else
                  7112+14*(s-132)
          else
            if s<141 then
              if s<137 then
                if s<135 then
                  7141
                else
                  7157+17*(s-135)
              else
                if s<139 then
                  7192+19*(s-137)
                else
                  7231+21*(s-139)
            else
              if s<145 then
                if s<143 then
                  7274+23*(s-141)
                else
                  7321+25*(s-143)
              else
                if s<147 then
                  7372+27*(s-145)
                else
                  7427+29*(s-147)
        else
          if s<164 then
            if s<156 then
              if s<152 then
                if s<150 then
                  7486
                else
                  7517+32*(s-150)
              else
                if s<154 then
                  7582+34*(s-152)
                else
                  7651+36*(s-154)
            else
              if s<160 then
                if s<158 then
                  7724+38*(s-156)
                else
                  7801+40*(s-158)
              else
                if s<162 then
                  7882+42*(s-160)
                else
                  7967+44*(s-162)
          else
            if s<171 then
              if s<167 then
                if s<165 then
                  8056
                else
                  8102+47*(s-165)
              else
                if s<169 then
                  8197+49*(s-167)
                else
                  8296+51*(s-169)
            else
              if s<175 then
                if s<173 then
                  8399+53*(s-171)
                else
                  8506+55*(s-173)
              else
                if s<177 then
                  8617+57*(s-175)
                else
                  8732+59*(s-177)
      else
        if s<209 then
          if s<194 then
            if s<186 then
              if s<182 then
                if s<180 then
                  8851
                else
                  8912+62*(s-180)
              else
                if s<184 then
                  9037+64*(s-182)
                else
                  9166+66*(s-184)
            else
              if s<190 then
                if s<188 then
                  9299+68*(s-186)
                else
                  9436+70*(s-188)
              else
                if s<192 then
                  9577+72*(s-190)
                else
                  9722+74*(s-192)
          else
            if s<201 then
              if s<197 then
                if s<195 then
                  9871
                else
                  9947+77*(s-195)
              else
                if s<199 then
                  10102+79*(s-197)
                else
                  10261+81*(s-199)
            else
              if s<205 then
                if s<203 then
                  10424+83*(s-201)
                else
                  10591+85*(s-203)
              else
                if s<207 then
                  10762+87*(s-205)
                else
                  10937+89*(s-207)
        else
          if s<224 then
            if s<216 then
              if s<212 then
                if s<210 then
                  11116
                else
                  11207+92*(s-210)
              else
                if s<214 then
                  11392+94*(s-212)
                else
                  11581+96*(s-214)
            else
              if s<220 then
                if s<218 then
                  11774+98*(s-216)
                else
                  11971+100*(s-218)
              else
                if s<222 then
                  12172+102*(s-220)
                else
                  12377+104*(s-222)
          else
            if s<231 then
              if s<227 then
                if s<225 then
                  12586
                else
                  12692+107*(s-225)
              else
                if s<229 then
                  12907+109*(s-227)
                else
                  13126+111*(s-229)
            else
              if s<235 then
                if s<233 then
                  13349+113*(s-231)
                else
                  13576+115*(s-233)
              else
                if s<237 then
                  13807+117*(s-235)
                else
                  14042+119*(s-237)
  else
    if s<358 then
      if s<298 then
        if s<268 then
          if s<253 then
            if s<246 then
              if s<242 then
                if s<240 then
                  14393
                else
                  14458+66*(s-240)
              else
                if s<244 then
                  14590+66*(s-242)
                else
                  14722+67*(s-244)
            else
              if s<249 then
                14856+67*(s-246)
              else
                15058+68*(s-249)
          else
            if s<260 then
              if s<256 then
                15331+69*(s-253)
              else
                15538+70*(s-256)
            else
              if s<264 then
                15818+71*(s-260)
              else
                16102+72*(s-264)
        else
          if s<283 then
            if s<275 then
              if s<271 then
                16390+73*(s-268)
              else
                if s<273 then
                  16609+73*(s-271)
                else
                  16756+74*(s-273)
            else
              if s<279 then
                if s<277 then
                  16904+74*(s-275)
                else
                  17053+75*(s-277)
              else
                if s<281 then
                  17203+75*(s-279)
                else
                  17354+76*(s-281)
          else
            if s<290 then
              if s<286 then
                if s<284 then
                  17506
                else
                  17582+77*(s-284)
              else
                if s<288 then
                  17736+77*(s-286)
                else
                  17890+78*(s-288)
            else
              if s<294 then
                if s<292 then
                  18046+78*(s-290)
                else
                  18202+79*(s-292)
              else
                if s<296 then
                  18360+79*(s-294)
                else
                  18518+80*(s-296)
      else
        if s<328 then
          if s<313 then
            if s<305 then
              if s<301 then
                18678+80*(s-298)
              else
                18919+81*(s-301)
            else
              if s<309 then
                19244+82*(s-305)
              else
                19573+83*(s-309)
          else
            if s<320 then
              if s<316 then
                19906+84*(s-313)
              else
                20158+85*(s-316)
            else
              if s<324 then
                20498+86*(s-320)
              else
                20842+87*(s-324)
        else
          if s<343 then
            if s<335 then
              if s<331 then
                21190+88*(s-328)
              else
                if s<333 then
                  21454+88*(s-331)
                else
                  21631+89*(s-333)
            else
              if s<339 then
                if s<337 then
                  21809+89*(s-335)
                else
                  21988+90*(s-337)
              else
                if s<341 then
                  22168+90*(s-339)
                else
                  22349+91*(s-341)
          else
            if s<350 then
              if s<346 then
                if s<344 then
                  22531
                else
                  22622+92*(s-344)
              else
                if s<348 then
                  22806+92*(s-346)
                else
                  22990+93*(s-348)
            else
              if s<354 then
                if s<352 then
                  23176+93*(s-350)
                else
                  23362+94*(s-352)
              else
                if s<356 then
                  23550+94*(s-354)
                else
                  23738+95*(s-356)
    else
      if s<418 then
        if s<388 then
          if s<373 then
            if s<365 then
              if s<361 then
                23928+95*(s-358)
              else
                24214+96*(s-361)
            else
              if s<369 then
                24599+97*(s-365)
              else
                24988+98*(s-369)
          else
            if s<380 then
              if s<376 then
                25381+99*(s-373)
              else
                25678+100*(s-376)
            else
              if s<384 then
                26078+101*(s-380)
              else
                26482+102*(s-384)
        else
          if s<403 then
            if s<395 then
              if s<391 then
                26890+103*(s-388)
              else
                if s<393 then
                  27199+103*(s-391)
                else
                  27406+104*(s-393)
            else
              if s<399 then
                if s<397 then
                  27614+104*(s-395)
                else
                  27823+105*(s-397)
              else
                if s<401 then
                  28033+105*(s-399)
                else
                  28244+106*(s-401)
          else
            if s<410 then
              if s<406 then
                if s<404 then
                  28456
                else
                  28562+107*(s-404)
              else
                if s<408 then
                  28776+107*(s-406)
                else
                  28990+108*(s-408)
            else
              if s<414 then
                if s<412 then
                  29206+108*(s-410)
                else
                  29422+109*(s-412)
              else
                if s<416 then
                  29640+109*(s-414)
                else
                  29858+110*(s-416)
      else
        if s<448 then
          if s<433 then
            if s<425 then
              if s<421 then
                30078+110*(s-418)
              else
                30409+111*(s-421)
            else
              if s<429 then
                30854+112*(s-425)
              else
                31303+113*(s-429)
          else
            if s<440 then
              if s<436 then
                31756+114*(s-433)
              else
                32098+115*(s-436)
            else
              if s<444 then
                32558+116*(s-440)
              else
                33022+117*(s-444)
        else
          if s<463 then
            if s<455 then
              if s<451 then
                33490+118*(s-448)
              else
                if s<453 then
                  33844+118*(s-451)
                else
                  34081+119*(s-453)
            else
              if s<459 then
                if s<457 then
                  34319+119*(s-455)
                else
                  34558+120*(s-457)
              else
                if s<461 then
                  34798+120*(s-459)
                else
                  35039+121*(s-461)
          else
            if s<470 then
              if s<466 then
                if s<464 then
                  35281
                else
                  35402+122*(s-464)
              else
                if s<468 then
                  35646+122*(s-466)
                else
                  35890+123*(s-468)
            else
              if s<474 then
                if s<472 then
                  36136+123*(s-470)
                else
                  36382+124*(s-472)
              else
                if s<476 then
                  36630+124*(s-474)
                else
                  36878+125*(s-476)

private theorem slice_0 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 478 32 (row 60 values) 14=true := by decide +kernel

private theorem rows : (List.range (order 60+1)).all (row 60 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<15 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14

theorem profile : Nonempty (Profile 60) :=
  profile_from_rows 60 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData60
