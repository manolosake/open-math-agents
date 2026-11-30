"""Figura vectorial del síndrome y la ley cúbica. NumPy y ReportLab."""
from math import cos, pi, sin, sqrt
from pathlib import Path
from runpy import run_path

import numpy as np
import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

dirbase=Path(__file__).resolve().parent
Reticula=run_path(str(dirbase/"contraste-reticulas.py"))["Reticula"]
hexagono=Reticula(sqrt(3)/2,.5)
cuadrada=Reticula(1.,0.)
fuentes=Path(reportlab.__file__).resolve().parent/"fonts"
for nombre,archivo in [("Vera","Vera.ttf"),("VeraNegrita","VeraBd.ttf")]:
    pdfmetrics.registerFont(TTFont(nombre,str(fuentes/archivo)))
c=canvas.Canvas(str(dirbase/"lecturas-de-reticula.pdf"),pagesize=(480,213),invariant=1,
                initialFontName="Vera")
c.setTitle("Región de síndromes y entrelazamiento relativo por modo")
c.setAuthor("Manuel Alejandro Ponce Martínez")
ink="#173542"
azul="#195C76"
cobre="#B45F31"


def texto(x,y,s,tam=9,color=ink,negrita=False):
    c.setFillColor(HexColor(color))
    c.setFont("VeraNegrita" if negrita else "Vera",tam)
    c.drawString(x,y,s)


def segmento(x0,y0,x1,y1,color="#C3CED2",grosor=.65):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(grosor)
    c.line(x0,y0,x1,y1)


def poligono(x,y,borde,fondo):
    p=c.beginPath()
    p.moveTo(x[0],y[0])
    for a,b in zip(x[1:],y[1:]):
        p.lineTo(a,b)
    p.close()
    c.setStrokeColor(HexColor(borde))
    c.setFillColor(HexColor(fondo))
    c.setLineWidth(1.)
    c.drawPath(p,stroke=1,fill=1)


texto(4,196,"Síndrome en una celda hexagonal",10,negrita=True)
xc,yc,esc=85.,102.,67.
vertices=2*pi*np.arange(6)/6+pi/6
radio=hexagono.b/sqrt(3)
poligono(xc+esc*radio*np.cos(vertices),yc+esc*radio*np.sin(vertices),"#8CA7B0","#F4F7F8")
segmento(xc-68,yc,xc+68,yc)
segmento(xc,yc-76,xc,yc+76)
ang=2*pi*np.arange(180)/180
co,si=np.cos(ang),np.sin(ang)
for d,color,fondo in [(1/32,azul,"#BAD8E5"),(1/128,cobre,"#F5C9AD")]:
    lo=np.zeros(len(ang));hi=np.full(len(ang),2.4*sqrt(d))
    for _ in range(40):
        m=(lo+hi)/2
        pos=hexagono.corregido(m*co,m*si,1-d)>=0
        lo,hi=np.where(pos,m,lo),np.where(pos,hi,m)
    poligono(xc+esc*lo*co,yc+esc*lo*si,color,fondo)
texto(160,99,"q",9)
texto(89,179,"p",9)
texto(9,8,"Margen 1/32",8,azul,True)
texto(94,8,"Margen 1/128",8,cobre,True)

texto(205,196,"Entrelazamiento relativo por margen cúbico",9.6,negrita=True)
x0,x1,y0,y1=235.,463.,44.,167.
def xplot(j):
    return x0+(j-4)*(x1-x0)/5
def yplot(v):
    return y0+(v-.38)*(y1-y0)/.09
for v in (.38,.4,.42,.44,.46):
    y=yplot(v)
    segmento(x0,y,x1,y,"#DBE2E6")
    texto(209,y-3,f"{v:.2f}".replace(".",","),7.7)
for j in range(4,10):
    x=xplot(j)
    segmento(x,y0,x,y0-3,"#82949B")
    lab=f"1/{2**j}"
    texto(x-(4.2*len(lab)/2),y0-14,lab,7.5)
segmento(x0,y0,x1,y0,"#82949B")
segmento(x0,y0,x0,y1,"#82949B")
for red,color in [(hexagono,azul),(cuadrada,cobre)]:
    piso=red.coeficientes()[1]
    c.setDash(3,2)
    segmento(x0,yplot(piso),x1,yplot(piso),color,.7)
    c.setDash()
    pts=[]
    for j in range(4,10):
        d=2.**(-j)
        _,e=red.integrar_en_disco(d)
        pts.append((xplot(j),yplot(e/d**3)))
    for (x,y),(xx,yy) in zip(pts,pts[1:]):
        segmento(x,y,xx,yy,color,1.3)
    for x,y in pts:
        c.setFillColor(HexColor(color))
        c.circle(x,y,2,stroke=0,fill=1)
texto(222,8,"Hexagonal",8,azul,True)
texto(292,8,"Cuadrada",8,cobre,True)
texto(366,8,"Discontinuas: límites",8)
c.showPage()
c.save()
