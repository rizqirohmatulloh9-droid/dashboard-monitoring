import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import time
import cv2
from PIL import Image, ImageTk
import numpy as np
import threading
import os
from datetime import datetime
import json
import queue
import screeninfo
import glob
from reportlab.lib.pagesizes import A4
from reportlab.lib import colors
from reportlab.lib.units import cm
from reportlab.lib.styles import getSampleStyleSheet, ParagraphStyle
from reportlab.lib.enums import TA_CENTER
from reportlab.platypus import (
    SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle
)

# Identitas hak cipta (dipakai di dashboard, display penonton, dan PDF)
COPYRIGHT_TEXT = "© 2026 Rizqi Rohmatulloh | NIM 2510632070003 | Hak Cipta Dilindungi"

class JudoTimer:
    def __init__(self, root):
        self.root = root
        self.root.title("Kumite Timer - Operator")
        self.root.geometry("1400x800")
        self.root.configure(bg="#2c3e50")
        
        # Timer variables
        self.running = False
        self.paused = False
        self.match_time = 240
        self.remaining_time = self.match_time
        self.time_up = False
        
        self.update_interval = 16
        self.timer_update_id = None
        
        # Score variables
        self.aka_score = 0
        self.ao_score = 0
        self.aka_senshu = False
        self.ao_senshu = False
        
        # History poin (Yuko=1, Waza-ari=2, Ippon=3)
        self.aka_history = {"Yuko": 0, "Waza-ari": 0, "Ippon": 0}
        self.ao_history = {"Yuko": 0, "Waza-ari": 0, "Ippon": 0}
        
        # Player info (default values)
        self.default_aka_name = "AKA"
        self.default_aka_contingent = "-"
        self.default_ao_name = "AO"
        self.default_ao_contingent = "-"
        
        # Player info (current values)
        self.aka_name = self.default_aka_name
        self.aka_contingent = self.default_aka_contingent
        self.ao_name = self.default_ao_name
        self.ao_contingent = self.default_ao_contingent
        
        # Judges
        self.ao_judges = {"CH1": False, "CH2": False, "CH3": False, "HC": False, "H": False}
        self.aka_judges = {"CH1": False, "CH2": False, "CH3": False, "HC": False, "H": False}
        
        # Display window
        self.display_window = None
        self.display_fullscreen = False
        
        # VAR popup
        self.var_message_popup = None
        self.var_current_decision = None
        
        # Camera and recording
        self.camera = None
        self.camera_running = False
        self.current_frame = None
        self.camera_window = None
        self.camera_update_id = None
        
        self.recording = False
        self.video_writer = None
        self.record_start_time = 0
        self.video_files = []
        self.recording_thread = None
        self.frame_capture_thread = None
        self.video_folder = "video_recordings"
        
        self.recording_queue = queue.Queue(maxsize=60)
        self.latest_frame = None
        self.recording_fps = 30
        self.frame_interval = 1.0 / self.recording_fps
        
        # VAR
        self.var_recording = False
        self.var_video_writer = None
        self.var_recording_thread = None
        self.var_recording_queue = queue.Queue(maxsize=60)
        self.var_record_start_time = 0
        self.var_video_files = []
        self.var_folder = os.path.join(self.video_folder, "var_recordings")
        self.var_auto_stop_id = None
        self.var_counter = 0
        
        self.current_video_segment = None
        self.current_video_file = None
        self.current_video_timestamp = None
        self.current_video_duration = None
        self.video_segments = []
        
        # Display judges labels
        self.display_aka_judge_labels = {}
        self.display_ao_judge_labels = {}
        
        self.display_last_update = 0
        self.display_update_interval = 16
        self.display_update_id = None
        
        self.camera_timer_label = None
        self.var_button = None
        
        self.setup_video_folder()
        self.setup_gui()
        
        # Bind tombol F11 untuk toggle fullscreen display
        self.root.bind('<F11>', lambda e: self.toggle_display_fullscreen())
        
    def setup_video_folder(self):
        if not os.path.exists(self.video_folder):
            os.makedirs(self.video_folder)
        if not os.path.exists(self.var_folder):
            os.makedirs(self.var_folder)
        # Folder khusus untuk hasil PDF pertandingan
        self.pdf_result_folder = "hasil_pertandingan"
        if not os.path.exists(self.pdf_result_folder):
            os.makedirs(self.pdf_result_folder)
        self.metadata_file = os.path.join(self.video_folder, "video_metadata.json")
        self.var_metadata_file = os.path.join(self.var_folder, "var_metadata.json")
        if not os.path.exists(self.metadata_file):
            with open(self.metadata_file, 'w') as f:
                json.dump([], f)
        if not os.path.exists(self.var_metadata_file):
            with open(self.var_metadata_file, 'w') as f:
                json.dump([], f)
    
    def get_second_monitor(self):
        """Mendapatkan informasi monitor kedua jika tersedia"""
        try:
            monitors = screeninfo.get_monitors()
            if len(monitors) > 1:
                return monitors[1]
            else:
                return monitors[0]
        except:
            return None
    
    def create_footer(self, parent, bg, font_size):
        """Membuat footer hak cipta di bagian bawah jendela"""
        footer = tk.Frame(parent, bg=bg)
        footer.pack(side=tk.BOTTOM, fill=tk.X)
        tk.Label(footer, text=COPYRIGHT_TEXT, font=("Arial", font_size, "bold"),
                 fg="white", bg=bg, pady=5).pack()
    
    def setup_gui(self):
        self.create_footer(self.root, "#1a252f", 10)
        main_frame = tk.Frame(self.root, bg="#2c3e50")
        main_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        main_frame.grid_columnconfigure(0, weight=2)
        main_frame.grid_columnconfigure(1, weight=1)
        main_frame.grid_rowconfigure(0, weight=1)
        
        # LEFT PANEL
        left_panel = tk.Frame(main_frame, bg="#2c3e50")
        left_panel.grid(row=0, column=0, sticky="nsew", padx=(0, 10))
        
        header_frame = tk.Frame(left_panel, bg="#2c3e50", height=60)
        header_frame.pack(fill=tk.X, pady=(0, 5))
        header_frame.pack_propagate(False)
        tk.Label(header_frame, text="KUMITE SCOREBOARD - OPERATOR", 
                font=("Arial", 22, "bold"), fg="white", bg="#2c3e50").pack(expand=True)
        
        # Time setting
        time_setting_frame = tk.Frame(header_frame, bg="#2c3e50")
        time_setting_frame.pack(fill=tk.X, pady=(0, 5))
        tk.Label(time_setting_frame, text="Set Waktu: ", font=("Arial", 10), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=(0, 5))
        tk.Label(time_setting_frame, text="M:", font=("Arial", 10), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=(5, 2))
        self.minute_var = tk.StringVar(value="4")
        minute_spinbox = tk.Spinbox(time_setting_frame, from_=0, to=30, textvariable=self.minute_var,
                                   width=4, font=("Arial", 10), bg="white", fg="black", justify=tk.CENTER)
        minute_spinbox.pack(side=tk.LEFT, padx=2)
        tk.Label(time_setting_frame, text="S:", font=("Arial", 10), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=(10, 2))
        self.second_var = tk.StringVar(value="0")
        second_spinbox = tk.Spinbox(time_setting_frame, from_=0, to=59, textvariable=self.second_var,
                                   width=4, font=("Arial", 10), bg="white", fg="black", justify=tk.CENTER)
        second_spinbox.pack(side=tk.LEFT, padx=2)
        set_time_button = tk.Button(time_setting_frame, text="SET", command=self.set_match_time,
                                   bg="#3498db", fg="white", font=("Arial", 9, "bold"), width=6, height=1)
        set_time_button.pack(side=tk.LEFT, padx=(15, 5))
        self.current_time_label = tk.Label(time_setting_frame, text="(04:00)", font=("Arial", 10), fg="#2ecc71", bg="#2c3e50")
        self.current_time_label.pack(side=tk.LEFT, padx=5)
        
        # Content frame
        content_frame = tk.Frame(left_panel, bg="#2c3e50")
        content_frame.pack(fill=tk.BOTH, expand=True)
        content_frame.grid_columnconfigure(0, weight=1)
        content_frame.grid_columnconfigure(1, weight=2)
        content_frame.grid_columnconfigure(2, weight=1)
        content_frame.grid_rowconfigure(0, weight=1)
        content_frame.grid_rowconfigure(1, weight=0)
        content_frame.grid_rowconfigure(2, weight=0)
        
        # AO Panel
        ao_frame = tk.Frame(content_frame, bg="#3498db", relief=tk.RAISED, bd=3)
        ao_frame.grid(row=0, column=0, sticky="nsew", padx=(0, 5), pady=5)
        ao_header = tk.Frame(ao_frame, bg="#2980b9", height=80)
        ao_header.pack(fill=tk.X)
        ao_header.pack_propagate(False)
        self.ao_name_var = tk.StringVar(value="AO")
        self.ao_name_label = tk.Label(ao_header, textvariable=self.ao_name_var, font=("Arial", 20, "bold"), fg="white", bg="#2980b9")
        self.ao_name_label.pack(expand=True, pady=(5, 0))
        self.ao_contingent_var = tk.StringVar(value="-")
        self.ao_contingent_label = tk.Label(ao_header, textvariable=self.ao_contingent_var, font=("Arial", 14), fg="white", bg="#2980b9")
        self.ao_contingent_label.pack(expand=True, pady=(0, 5))
        ao_edit_button = tk.Button(ao_header, text="✎", font=("Arial", 10, "bold"), bg="#1abc9c", fg="white", width=3, height=1,
                                   command=lambda: self.edit_player_info('ao'))
        ao_edit_button.place(x=10, y=10)
        ao_score_frame = tk.Frame(ao_frame, bg="#3498db")
        ao_score_frame.pack(fill=tk.BOTH, expand=True, padx=20, pady=20)
        tk.Label(ao_score_frame, text="SCORE", font=("Arial", 20, "bold"), fg="white", bg="#3498db").pack()
        self.ao_score_label = tk.Label(ao_score_frame, text="0", font=("Arial", 72, "bold"), fg="white", bg="#3498db")
        self.ao_score_label.pack(expand=True)
        ao_senshu_frame = tk.Frame(ao_frame, bg="#3498db")
        ao_senshu_frame.pack(fill=tk.X, pady=(0, 10))
        self.ao_senshu_var = tk.StringVar(value="")
        tk.Label(ao_senshu_frame, textvariable=self.ao_senshu_var, font=("Arial", 18, "bold"), fg="yellow", bg="#3498db").pack()
        
        # Center Panel
        center_frame = tk.Frame(content_frame, bg="#2c3e50")
        center_frame.grid(row=0, column=1, sticky="nsew", padx=5, pady=5)
        timer_frame = tk.Frame(center_frame, bg="#2c3e50")
        timer_frame.pack(pady=(20, 10))
        self.timer_label = tk.Label(timer_frame, text="04:00:00", font=("Arial", 56, "bold"), fg="white", bg="#2c3e50")
        self.timer_label.pack()
        self.status_label = tk.Label(center_frame, text="HAJIME", font=("Arial", 20, "bold"), fg="white", bg="#2c3e50")
        self.status_label.pack()
        
        button_frame = tk.Frame(center_frame, bg="#2c3e50")
        button_frame.pack(pady=20)
        top_button_frame = tk.Frame(button_frame, bg="#2c3e50")
        top_button_frame.pack()
        self.start_button = tk.Button(top_button_frame, text="START", font=("Arial", 14, "bold"), bg="#27ae60", fg="white", width=10, command=self.start_timer)
        self.start_button.pack(side=tk.LEFT, padx=5)
        self.pause_button = tk.Button(top_button_frame, text="PAUSE", font=("Arial", 14, "bold"), bg="#f39c12", fg="white", width=10, command=self.pause_timer, state=tk.DISABLED)
        self.pause_button.pack(side=tk.LEFT, padx=5)
        self.continue_button = tk.Button(top_button_frame, text="CONTINUE", font=("Arial", 14, "bold"), bg="#3498db", fg="white", width=10, command=self.continue_timer, state=tk.DISABLED)
        self.continue_button.pack(side=tk.LEFT, padx=5)
        
        self.recording_status_frame = tk.Frame(center_frame, bg="#2c3e50")
        self.recording_status_frame.pack(pady=5)
        self.recording_status_label = tk.Label(self.recording_status_frame, text="● Perekaman: Tidak Aktif", font=("Arial", 10), fg="#e74c3c", bg="#2c3e50")
        self.recording_status_label.pack()
        self.var_status_frame = tk.Frame(center_frame, bg="#2c3e50")
        self.var_status_frame.pack(pady=2)
        self.var_status_label = tk.Label(self.var_status_frame, text="● VAR: Tidak Aktif", font=("Arial", 10), fg="#7f8c8d", bg="#2c3e50")
        self.var_status_label.pack()
        
        # AKA Panel
        aka_frame = tk.Frame(content_frame, bg="#e74c3c", relief=tk.RAISED, bd=3)
        aka_frame.grid(row=0, column=2, sticky="nsew", padx=(5, 0), pady=5)
        aka_header = tk.Frame(aka_frame, bg="#c0392b", height=80)
        aka_header.pack(fill=tk.X)
        aka_header.pack_propagate(False)
        self.aka_name_var = tk.StringVar(value="AKA")
        self.aka_name_label = tk.Label(aka_header, textvariable=self.aka_name_var, font=("Arial", 20, "bold"), fg="white", bg="#c0392b")
        self.aka_name_label.pack(expand=True, pady=(5, 0))
        self.aka_contingent_var = tk.StringVar(value="-")
        self.aka_contingent_label = tk.Label(aka_header, textvariable=self.aka_contingent_var, font=("Arial", 14), fg="white", bg="#c0392b")
        self.aka_contingent_label.pack(expand=True, pady=(0, 5))
        aka_edit_button = tk.Button(aka_header, text="✎", font=("Arial", 10, "bold"), bg="#1abc9c", fg="white", width=3, height=1,
                                   command=lambda: self.edit_player_info('aka'))
        aka_edit_button.place(x=10, y=10)
        aka_score_frame = tk.Frame(aka_frame, bg="#e74c3c")
        aka_score_frame.pack(fill=tk.BOTH, expand=True, padx=20, pady=20)
        tk.Label(aka_score_frame, text="SCORE", font=("Arial", 20, "bold"), fg="white", bg="#e74c3c").pack()
        self.aka_score_label = tk.Label(aka_score_frame, text="0", font=("Arial", 72, "bold"), fg="white", bg="#e74c3c")
        self.aka_score_label.pack(expand=True)
        aka_senshu_frame = tk.Frame(aka_frame, bg="#e74c3c")
        aka_senshu_frame.pack(fill=tk.X, pady=(0, 10))
        self.aka_senshu_var = tk.StringVar(value="")
        tk.Label(aka_senshu_frame, textvariable=self.aka_senshu_var, font=("Arial", 18, "bold"), fg="yellow", bg="#e74c3c").pack()
        
        # Judges Control
        judges_frame = tk.Frame(content_frame, bg="#2c3e50")
        judges_frame.grid(row=1, column=0, columnspan=3, sticky="ew", padx=5, pady=(10, 5))
        tk.Label(judges_frame, text="JUDGES CONTROL", font=("Arial", 16, "bold"), fg="white", bg="#2c3e50").pack(pady=(0, 10))
        judges_control_frame = tk.Frame(judges_frame, bg="#2c3e50")
        judges_control_frame.pack()
        
        # AO Judges
        ao_judges_frame = tk.Frame(judges_control_frame, bg="#2c3e50")
        ao_judges_frame.pack(side=tk.LEFT, padx=20)
        tk.Label(ao_judges_frame, text="AO Judges", font=("Arial", 12, "bold"), fg="white", bg="#2c3e50").pack()
        ao_judges_icons = tk.Frame(ao_judges_frame, bg="#2c3e50")
        ao_judges_icons.pack(pady=5)
        self.ao_judge_labels = {}
        judge_positions = ["CH1", "CH2", "CH3", "HC", "H"]
        for judge in judge_positions:
            frame = tk.Frame(ao_judges_icons, bg="#2c3e50")
            frame.pack(side=tk.LEFT, padx=3)
            label = tk.Label(frame, text=judge, font=("Arial", 12, "bold"), fg="white", bg="#34495e", width=4, relief=tk.RAISED, bd=2)
            label.pack()
            label.bind("<Button-1>", lambda e, j=judge: self.toggle_judge('ao', j))
            self.ao_judge_labels[judge] = label
        tk.Frame(judges_control_frame, bg="#7f8c8d", width=2, height=40).pack(side=tk.LEFT, padx=20)
        
        # AKA Judges
        aka_judges_frame = tk.Frame(judges_control_frame, bg="#2c3e50")
        aka_judges_frame.pack(side=tk.LEFT, padx=20)
        tk.Label(aka_judges_frame, text="AKA Judges", font=("Arial", 12, "bold"), fg="white", bg="#2c3e50").pack()
        aka_judges_icons = tk.Frame(aka_judges_frame, bg="#2c3e50")
        aka_judges_icons.pack(pady=5)
        self.aka_judge_labels = {}
        for judge in judge_positions:
            frame = tk.Frame(aka_judges_icons, bg="#2c3e50")
            frame.pack(side=tk.LEFT, padx=3)
            label = tk.Label(frame, text=judge, font=("Arial", 12, "bold"), fg="white", bg="#34495e", width=4, relief=tk.RAISED, bd=2)
            label.pack()
            label.bind("<Button-1>", lambda e, j=judge: self.toggle_judge('aka', j))
            self.aka_judge_labels[judge] = label
        
        # Baris tombol: Reset All Judges, RESET, SHOW DISPLAY (ukuran sama)
        button_row = tk.Frame(judges_frame, bg="#2c3e50")
        button_row.pack(pady=10)
        btn_width = 15
        btn_height = 1
        btn_font = ("Arial", 11, "bold")
        reset_judges_btn = tk.Button(button_row, text="Reset All Judges", bg="#9b59b6", fg="white", font=btn_font, width=btn_width, height=btn_height, command=self.reset_all_judges)
        reset_judges_btn.pack(side=tk.LEFT, padx=5)
        reset_match_btn = tk.Button(button_row, text="RESET", bg="#e74c3c", fg="white", font=btn_font, width=btn_width, height=btn_height, command=self.reset_match)
        reset_match_btn.pack(side=tk.LEFT, padx=5)
        show_display_btn = tk.Button(button_row, text="SHOW DISPLAY", bg="#9b59b6", fg="white", font=btn_font, width=btn_width, height=btn_height, command=self.show_display_window)
        show_display_btn.pack(side=tk.LEFT, padx=5)
        export_pdf_btn = tk.Button(button_row, text="EXPORT PDF", bg="#16a085", fg="white", font=btn_font, width=btn_width, height=btn_height, command=self.manual_export_result_pdf)
        export_pdf_btn.pack(side=tk.LEFT, padx=5)
        
        # Score Control - with History
        score_control_frame = tk.Frame(content_frame, bg="#2c3e50")
        score_control_frame.grid(row=2, column=0, columnspan=3, sticky="ew", padx=5, pady=(5, 0))
        
        # AO Controls (kiri)
        ao_controls_frame = tk.Frame(score_control_frame, bg="#2c3e50")
        ao_controls_frame.pack(side=tk.LEFT, padx=20, pady=10)
        tk.Label(ao_controls_frame, text="AO CONTROLS", font=("Arial", 14, "bold"), fg="white", bg="#2c3e50").pack(pady=(0, 10))
        ao_buttons_frame = tk.Frame(ao_controls_frame, bg="#2c3e50")
        ao_buttons_frame.pack()
        
        yuko_ao_frame = tk.Frame(ao_buttons_frame, bg="#2c3e50")
        yuko_ao_frame.grid(row=0, column=0, columnspan=3, padx=3, pady=3)
        tk.Button(yuko_ao_frame, text="YUKO +1", bg="#2980b9", fg="white", font=("Arial", 10, "bold"), width=8, command=lambda: self.adjust_score('ao', 1)).pack(side=tk.LEFT, padx=2)
        tk.Button(yuko_ao_frame, text="YUKO -1", bg="#34495e", fg="white", font=("Arial", 10, "bold"), width=8, command=lambda: self.adjust_score('ao', -1)).pack(side=tk.LEFT, padx=2)
        tk.Label(yuko_ao_frame, text="(1)", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=5)
        
        wazaari_ao_frame = tk.Frame(ao_buttons_frame, bg="#2c3e50")
        wazaari_ao_frame.grid(row=1, column=0, columnspan=3, padx=3, pady=3)
        tk.Button(wazaari_ao_frame, text="WAZA-ARI +2", bg="#2980b9", fg="white", font=("Arial", 10, "bold"), width=10, command=lambda: self.adjust_score('ao', 2)).pack(side=tk.LEFT, padx=2)
        tk.Button(wazaari_ao_frame, text="WAZA-ARI -2", bg="#34495e", fg="white", font=("Arial", 10, "bold"), width=10, command=lambda: self.adjust_score('ao', -2)).pack(side=tk.LEFT, padx=2)
        tk.Label(wazaari_ao_frame, text="(2)", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=5)
        
        ippon_ao_frame = tk.Frame(ao_buttons_frame, bg="#2c3e50")
        ippon_ao_frame.grid(row=2, column=0, columnspan=3, padx=3, pady=3)
        tk.Button(ippon_ao_frame, text="IPPON +3", bg="#2980b9", fg="white", font=("Arial", 10, "bold"), width=8, command=lambda: self.adjust_score('ao', 3)).pack(side=tk.LEFT, padx=2)
        tk.Button(ippon_ao_frame, text="IPPON -3", bg="#34495e", fg="white", font=("Arial", 10, "bold"), width=8, command=lambda: self.adjust_score('ao', -3)).pack(side=tk.LEFT, padx=2)
        tk.Label(ippon_ao_frame, text="(3)", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=5)
        tk.Button(ao_buttons_frame, text="SENSHU", bg="#2980b9", fg="white", font=("Arial", 11, "bold"), command=lambda: self.toggle_senshu('ao')).grid(row=3, column=0, columnspan=3, pady=10, sticky=tk.EW)
        
        # HISTORY AO
        ao_history_frame = tk.Frame(ao_controls_frame, bg="#2c3e50", relief=tk.GROOVE, bd=2)
        ao_history_frame.pack(pady=(10,0), fill=tk.X)
        tk.Label(ao_history_frame, text="📊 HISTORY POIN", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack()
        self.ao_history_labels = {}
        for jenis in ["Yuko", "Waza-ari", "Ippon"]:
            frame = tk.Frame(ao_history_frame, bg="#2c3e50")
            frame.pack(fill=tk.X, padx=5, pady=2)
            tk.Label(frame, text=f"{jenis}:", font=("Arial", 10), fg="white", bg="#2c3e50", width=10, anchor="w").pack(side=tk.LEFT)
            lbl = tk.Label(frame, text="0", font=("Arial", 10, "bold"), fg="#f1c40f", bg="#2c3e50", width=5)
            lbl.pack(side=tk.LEFT)
            self.ao_history_labels[jenis] = lbl
        
        # separator
        tk.Frame(score_control_frame, bg="#7f8c8d", width=2, height=200).pack(side=tk.LEFT, padx=20)
        
        # AKA Controls (kanan)
        aka_controls_frame = tk.Frame(score_control_frame, bg="#2c3e50")
        aka_controls_frame.pack(side=tk.RIGHT, padx=20, pady=10)
        tk.Label(aka_controls_frame, text="AKA CONTROLS", font=("Arial", 14, "bold"), fg="white", bg="#2c3e50").pack(pady=(0, 10))
        aka_buttons_frame = tk.Frame(aka_controls_frame, bg="#2c3e50")
        aka_buttons_frame.pack()
        
        yuko_aka_frame = tk.Frame(aka_buttons_frame, bg="#2c3e50")
        yuko_aka_frame.grid(row=0, column=0, columnspan=3, padx=3, pady=3)
        tk.Button(yuko_aka_frame, text="YUKO +1", bg="#c0392b", fg="white", font=("Arial", 10, "bold"), width=8, command=lambda: self.adjust_score('aka', 1)).pack(side=tk.LEFT, padx=2)
        tk.Button(yuko_aka_frame, text="YUKO -1", bg="#34495e", fg="white", font=("Arial", 10, "bold"), width=8, command=lambda: self.adjust_score('aka', -1)).pack(side=tk.LEFT, padx=2)
        tk.Label(yuko_aka_frame, text="(1)", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=5)
        
        wazaari_aka_frame = tk.Frame(aka_buttons_frame, bg="#2c3e50")
        wazaari_aka_frame.grid(row=1, column=0, columnspan=3, padx=3, pady=3)
        tk.Button(wazaari_aka_frame, text="WAZA-ARI +2", bg="#c0392b", fg="white", font=("Arial", 10, "bold"), width=10, command=lambda: self.adjust_score('aka', 2)).pack(side=tk.LEFT, padx=2)
        tk.Button(wazaari_aka_frame, text="WAZA-ARI -2", bg="#34495e", fg="white", font=("Arial", 10, "bold"), width=10, command=lambda: self.adjust_score('aka', -2)).pack(side=tk.LEFT, padx=2)
        tk.Label(wazaari_aka_frame, text="(2)", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=5)
        
        ippon_aka_frame = tk.Frame(aka_buttons_frame, bg="#2c3e50")
        ippon_aka_frame.grid(row=2, column=0, columnspan=3, padx=3, pady=3)
        tk.Button(ippon_aka_frame, text="IPPON +3", bg="#c0392b", fg="white", font=("Arial", 10, "bold"), width=8, command=lambda: self.adjust_score('aka', 3)).pack(side=tk.LEFT, padx=2)
        tk.Button(ippon_aka_frame, text="IPPON -3", bg="#34495e", fg="white", font=("Arial", 10, "bold"), width=8, command=lambda: self.adjust_score('aka', -3)).pack(side=tk.LEFT, padx=2)
        tk.Label(ippon_aka_frame, text="(3)", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack(side=tk.LEFT, padx=5)
        tk.Button(aka_buttons_frame, text="SENSHU", bg="#c0392b", fg="white", font=("Arial", 11, "bold"), command=lambda: self.toggle_senshu('aka')).grid(row=3, column=0, columnspan=3, pady=10, sticky=tk.EW)
        
        # HISTORY AKA
        aka_history_frame = tk.Frame(aka_controls_frame, bg="#2c3e50", relief=tk.GROOVE, bd=2)
        aka_history_frame.pack(pady=(10,0), fill=tk.X)
        tk.Label(aka_history_frame, text="📊 HISTORY POIN", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack()
        self.aka_history_labels = {}
        for jenis in ["Yuko", "Waza-ari", "Ippon"]:
            frame = tk.Frame(aka_history_frame, bg="#2c3e50")
            frame.pack(fill=tk.X, padx=5, pady=2)
            tk.Label(frame, text=f"{jenis}:", font=("Arial", 10), fg="white", bg="#2c3e50", width=10, anchor="w").pack(side=tk.LEFT)
            lbl = tk.Label(frame, text="0", font=("Arial", 10, "bold"), fg="#f1c40f", bg="#2c3e50", width=5)
            lbl.pack(side=tk.LEFT)
            self.aka_history_labels[jenis] = lbl
        
        # RIGHT PANEL (Camera)
        right_panel = tk.Frame(main_frame, bg="#2c3e50")
        right_panel.grid(row=0, column=1, sticky="nsew")
        
        camera_header = tk.Frame(right_panel, bg="#34495e", height=150)
        camera_header.pack(fill=tk.X)
        camera_header.pack_propagate(False)
        tk.Label(camera_header, text="LIVE CAMERA", font=("Arial", 18, "bold"), fg="white", bg="#34495e").pack(pady=(10, 5))
        
        camera_time_frame = tk.Frame(camera_header, bg="#34495e")
        camera_time_frame.pack(pady=(0, 5))
        tk.Label(camera_time_frame, text="Set Waktu:", font=("Arial", 10), fg="white", bg="#34495e").pack(side=tk.LEFT, padx=(0, 5))
        tk.Label(camera_time_frame, text="M:", font=("Arial", 10), fg="white", bg="#34495e").pack(side=tk.LEFT, padx=(0, 2))
        self.cam_minute_var = tk.StringVar(value="4")
        cam_minute_spinbox = tk.Spinbox(camera_time_frame, from_=0, to=30, textvariable=self.cam_minute_var,
                                       width=4, font=("Arial", 10), bg="white", fg="black", justify=tk.CENTER)
        cam_minute_spinbox.pack(side=tk.LEFT, padx=2)
        tk.Label(camera_time_frame, text="S:", font=("Arial", 10), fg="white", bg="#34495e").pack(side=tk.LEFT, padx=(5, 2))
        self.cam_second_var = tk.StringVar(value="0")
        cam_second_spinbox = tk.Spinbox(camera_time_frame, from_=0, to=59, textvariable=self.cam_second_var,
                                       width=4, font=("Arial", 10), bg="white", fg="black", justify=tk.CENTER)
        cam_second_spinbox.pack(side=tk.LEFT, padx=2)
        cam_set_time_button = tk.Button(camera_time_frame, text="SET", command=self.set_match_time_from_camera,
                                       bg="#3498db", fg="white", font=("Arial", 9, "bold"), width=6)
        cam_set_time_button.pack(side=tk.LEFT, padx=(10, 5))
        
        video_controls_frame = tk.Frame(camera_header, bg="#34495e")
        video_controls_frame.pack(pady=(0, 5))
        tk.Button(video_controls_frame, text="VIEW RECORDINGS", bg="#9b59b6", fg="white", font=("Arial", 10, "bold"), command=self.show_video_library).pack(side=tk.LEFT, padx=5)
        tk.Button(video_controls_frame, text="VIEW VAR", bg="#e67e22", fg="white", font=("Arial", 10, "bold"), command=self.show_var_library).pack(side=tk.LEFT, padx=5)
        
        camera_control_frame = tk.Frame(right_panel, bg="#2c3e50")
        camera_control_frame.pack(fill=tk.X, pady=(5, 5))
        tk.Button(camera_control_frame, text="START CAMERA", bg="#27ae60", fg="white", font=("Arial", 11, "bold"), command=self.start_camera).pack(side=tk.LEFT, padx=5, pady=5)
        tk.Button(camera_control_frame, text="STOP CAMERA", bg="#e74c3c", fg="white", font=("Arial", 11, "bold"), command=self.stop_camera).pack(side=tk.LEFT, padx=5, pady=5)
        tk.Button(camera_control_frame, text="FULLSCREEN", bg="#9b59b6", fg="white", font=("Arial", 11, "bold"), command=self.show_camera_fullscreen).pack(side=tk.LEFT, padx=5, pady=5)
        self.var_button = tk.Button(camera_control_frame, text="VAR", bg="#e67e22", fg="white", font=("Arial", 11, "bold", "underline"), width=8, command=self.trigger_var)
        self.var_button.pack(side=tk.LEFT, padx=5, pady=5)
        
        var_decision_frame = tk.Frame(camera_control_frame, bg="#2c3e50")
        var_decision_frame.pack(side=tk.LEFT, padx=5)
        tk.Button(var_decision_frame, text="VAR YES", bg="#27ae60", fg="white", font=("Arial", 11, "bold"), width=8, command=lambda: self.toggle_var_message("YES")).pack(side=tk.LEFT, padx=2)
        tk.Button(var_decision_frame, text="VAR NO", bg="#e74c3c", fg="white", font=("Arial", 11, "bold"), width=8, command=lambda: self.toggle_var_message("NO")).pack(side=tk.LEFT, padx=2)
        
        camera_display_frame = tk.Frame(right_panel, bg="black", relief=tk.SUNKEN, bd=3)
        camera_display_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0, 10))
        self.camera_label = tk.Label(camera_display_frame, bg="black")
        self.camera_label.pack(expand=True, fill=tk.BOTH)
        
        self.camera_timer_frame = tk.Frame(camera_display_frame, bg="black")
        self.camera_timer_frame.place(relx=0.5, rely=0.95, anchor="center")
        self.camera_timer_label = tk.Label(self.camera_timer_frame, text="04:00:00", font=("Arial", 36, "bold"), fg="white", bg="black", padx=20, pady=10)
        self.camera_timer_label.pack()
        
        camera_status_frame = tk.Frame(right_panel, bg="#2c3e50")
        camera_status_frame.pack(fill=tk.X, pady=(0, 10))
        self.camera_status_label = tk.Label(camera_status_frame, text="● Kamera tidak aktif", font=("Arial", 11), fg="#e74c3c", bg="#2c3e50")
        self.camera_status_label.pack()
        
        info_frame = tk.Frame(right_panel, bg="#2c3e50")
        info_frame.pack(fill=tk.X, pady=(0, 10))
        tk.Label(info_frame, text="Tips Perekaman:", font=("Arial", 10, "bold"), fg="white", bg="#2c3e50").pack(anchor=tk.W, padx=10)
        tk.Label(info_frame, text="• Perekaman otomatis saat timer START", font=("Arial", 9), fg="#bdc3c7", bg="#2c3e50").pack(anchor=tk.W, padx=20)
        tk.Label(info_frame, text="• VAR: Rekam segmen saat PAUSE (dapat dilakukan berulang)", font=("Arial", 9), fg="#e67e22", bg="#2c3e50").pack(anchor=tk.W, padx=20)
        tk.Label(info_frame, text="• Video disimpan di folder 'video_recordings'", font=("Arial", 9), fg="#bdc3c7", bg="#2c3e50").pack(anchor=tk.W, padx=20)
        tk.Label(info_frame, text="• Tombol VAR YES/NO: klik sekali muncul pesan, klik lagi hilangkan", font=("Arial", 9), fg="#2ecc71", bg="#2c3e50").pack(anchor=tk.W, padx=20)
    
    # ==================== VIDEO LIBRARY ====================
    def get_video_files_from_folder(self, folder_path):
        """Mendapatkan daftar file video yang benar-benar ada di folder"""
        video_extensions = ['*.mp4', '*.avi', '*.mov', '*.mkv', '*.mpeg', '*.mpg', '*.webm']
        video_files = []
        
        for ext in video_extensions:
            pattern = os.path.join(folder_path, ext)
            video_files.extend(glob.glob(pattern))
        
        # Sort by modification time (newest first)
        video_files.sort(key=lambda x: os.path.getmtime(x), reverse=True)
        
        return video_files
    
    def parse_video_filename(self, filepath):
        """Mengurai informasi dari nama file video"""
        filename = os.path.basename(filepath)
        
        # Coba parse untuk file match (format: match_timestamp_akaName_vs_aoName.mp4)
        if filename.startswith('match_'):
            parts = filename.replace('.mp4', '').split('_')
            if len(parts) >= 4:
                timestamp = parts[1]
                # Ambil nama dari sisa string
                name_part = '_'.join(parts[2:])
                if '_vs_' in name_part:
                    names = name_part.split('_vs_')
                    aka_name = names[0] if len(names) > 0 else "AKA"
                    ao_name = names[1] if len(names) > 1 else "AO"
                else:
                    aka_name = "AKA"
                    ao_name = "AO"
                
                # Baca metadata dari file JSON jika ada
                try:
                    with open(self.metadata_file, 'r') as f:
                        metadata_list = json.load(f)
                        for meta in metadata_list:
                            if meta.get('filepath') == filepath:
                                return {
                                    'timestamp': meta.get('timestamp', timestamp),
                                    'aka_name': meta.get('aka_name', aka_name),
                                    'ao_name': meta.get('ao_name', ao_name),
                                    'aka_score': meta.get('aka_score', 0),
                                    'ao_score': meta.get('ao_score', 0),
                                    'filepath': filepath,
                                    'filename': filename
                                }
                except:
                    pass
                
                return {
                    'timestamp': timestamp,
                    'aka_name': aka_name,
                    'ao_name': ao_name,
                    'aka_score': 0,
                    'ao_score': 0,
                    'filepath': filepath,
                    'filename': filename
                }
        
        # Untuk file yang tidak match format
        mod_time = datetime.fromtimestamp(os.path.getmtime(filepath))
        return {
            'timestamp': mod_time.strftime("%Y%m%d_%H%M%S"),
            'aka_name': "Unknown",
            'ao_name': "Unknown",
            'aka_score': 0,
            'ao_score': 0,
            'filepath': filepath,
            'filename': filename
        }
    
    def show_video_library(self):
        """Menampilkan jendela library rekaman pertandingan"""
        library_window = tk.Toplevel(self.root)
        library_window.title("Video Library - Match Recordings")
        library_window.geometry("1000x600")
        library_window.configure(bg="#2c3e50")
        
        # Header
        header_frame = tk.Frame(library_window, bg="#34495e", height=60)
        header_frame.pack(fill=tk.X)
        header_frame.pack_propagate(False)
        tk.Label(header_frame, text="📹 MATCH RECORDINGS LIBRARY", font=("Arial", 18, "bold"), 
                fg="white", bg="#34495e").pack(expand=True)
        
        # Main content frame
        content_frame = tk.Frame(library_window, bg="#2c3e50")
        content_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # Listbox frame
        list_frame = tk.Frame(content_frame, bg="#2c3e50")
        list_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 10))
        
        tk.Label(list_frame, text="Daftar Rekaman:", font=("Arial", 12, "bold"), 
                fg="white", bg="#2c3e50").pack(anchor=tk.W, pady=(0, 5))
        
        # Scrollbar untuk listbox
        scrollbar = tk.Scrollbar(list_frame)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        
        self.video_listbox = tk.Listbox(list_frame, yscrollcommand=scrollbar.set, 
                                        font=("Arial", 10), bg="#34495e", fg="white",
                                        selectbackground="#3498db", height=20)
        self.video_listbox.pack(fill=tk.BOTH, expand=True)
        scrollbar.config(command=self.video_listbox.yview)
        
        # Preview frame
        preview_frame = tk.Frame(content_frame, bg="#2c3e50", width=400)
        preview_frame.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)
        preview_frame.pack_propagate(False)
        
        tk.Label(preview_frame, text="Preview:", font=("Arial", 12, "bold"), 
                fg="white", bg="#2c3e50").pack(anchor=tk.W, pady=(0, 5))
        
        self.preview_label = tk.Label(preview_frame, bg="black", text="Select a video\nfrom the list", 
                                      font=("Arial", 14), fg="white", relief=tk.SUNKEN, bd=2)
        self.preview_label.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        
        # Info frame
        info_frame = tk.Frame(preview_frame, bg="#34495e", relief=tk.GROOVE, bd=2)
        info_frame.pack(fill=tk.X, pady=(0, 10))
        
        self.video_info_label = tk.Label(info_frame, text="No video selected", 
                                         font=("Arial", 10), fg="white", bg="#34495e",
                                         wraplength=380, justify=tk.LEFT)
        self.video_info_label.pack(padx=10, pady=10)
        
        # Button frame
        button_frame = tk.Frame(preview_frame, bg="#2c3e50")
        button_frame.pack(fill=tk.X)
        
        play_btn = tk.Button(button_frame, text="▶ PLAY VIDEO", bg="#27ae60", fg="white",
                            font=("Arial", 11, "bold"), command=self.play_selected_video)
        play_btn.pack(side=tk.LEFT, padx=5)
        
        open_folder_btn = tk.Button(button_frame, text="📁 OPEN FOLDER", bg="#3498db", fg="white",
                                   font=("Arial", 11, "bold"), command=self.open_video_folder)
        open_folder_btn.pack(side=tk.LEFT, padx=5)
        
        refresh_btn = tk.Button(button_frame, text="⟳ REFRESH", bg="#f39c12", fg="white",
                               font=("Arial", 11, "bold"), command=lambda: self.load_video_list(self.video_listbox, self.preview_label, self.video_info_label))
        refresh_btn.pack(side=tk.LEFT, padx=5)
        
        # Load video list
        self.load_video_list(self.video_listbox, self.preview_label, self.video_info_label)
        
        # Bind selection event
        self.video_listbox.bind('<<ListboxSelect>>', lambda e: self.on_video_select(self.video_listbox, self.video_info_label, self.preview_label))
        
        # Close button
        close_btn = tk.Button(library_window, text="CLOSE", bg="#e74c3c", fg="white",
                             font=("Arial", 11, "bold"), command=library_window.destroy)
        close_btn.pack(pady=10)
    
    def show_var_library(self):
        """Menampilkan jendela library rekaman VAR"""
        library_window = tk.Toplevel(self.root)
        library_window.title("VAR Library - Video Assistant Referee")
        library_window.geometry("1000x600")
        library_window.configure(bg="#2c3e50")
        
        # Header
        header_frame = tk.Frame(library_window, bg="#e67e22", height=60)
        header_frame.pack(fill=tk.X)
        header_frame.pack_propagate(False)
        tk.Label(header_frame, text="🎥 VAR RECORDINGS LIBRARY", font=("Arial", 18, "bold"), 
                fg="white", bg="#e67e22").pack(expand=True)
        
        # Main content frame
        content_frame = tk.Frame(library_window, bg="#2c3e50")
        content_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # Listbox frame
        list_frame = tk.Frame(content_frame, bg="#2c3e50")
        list_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 10))
        
        tk.Label(list_frame, text="Daftar Rekaman VAR:", font=("Arial", 12, "bold"), 
                fg="white", bg="#2c3e50").pack(anchor=tk.W, pady=(0, 5))
        
        # Scrollbar untuk listbox
        scrollbar = tk.Scrollbar(list_frame)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        
        self.var_listbox = tk.Listbox(list_frame, yscrollcommand=scrollbar.set, 
                                      font=("Arial", 10), bg="#34495e", fg="white",
                                      selectbackground="#e67e22", height=20)
        self.var_listbox.pack(fill=tk.BOTH, expand=True)
        scrollbar.config(command=self.var_listbox.yview)
        
        # Preview frame
        preview_frame = tk.Frame(content_frame, bg="#2c3e50", width=400)
        preview_frame.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)
        preview_frame.pack_propagate(False)
        
        tk.Label(preview_frame, text="Preview:", font=("Arial", 12, "bold"), 
                fg="white", bg="#2c3e50").pack(anchor=tk.W, pady=(0, 5))
        
        self.var_preview_label = tk.Label(preview_frame, bg="black", text="Select a VAR video\nfrom the list", 
                                          font=("Arial", 14), fg="white", relief=tk.SUNKEN, bd=2)
        self.var_preview_label.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        
        # Info frame
        info_frame = tk.Frame(preview_frame, bg="#34495e", relief=tk.GROOVE, bd=2)
        info_frame.pack(fill=tk.X, pady=(0, 10))
        
        self.var_info_label = tk.Label(info_frame, text="No video selected", 
                                       font=("Arial", 10), fg="white", bg="#34495e",
                                       wraplength=380, justify=tk.LEFT)
        self.var_info_label.pack(padx=10, pady=10)
        
        # Button frame
        button_frame = tk.Frame(preview_frame, bg="#2c3e50")
        button_frame.pack(fill=tk.X)
        
        play_btn = tk.Button(button_frame, text="▶ PLAY VIDEO", bg="#27ae60", fg="white",
                            font=("Arial", 11, "bold"), command=self.play_selected_var_video)
        play_btn.pack(side=tk.LEFT, padx=5)
        
        open_folder_btn = tk.Button(button_frame, text="📁 OPEN FOLDER", bg="#3498db", fg="white",
                                   font=("Arial", 11, "bold"), command=self.open_var_folder)
        open_folder_btn.pack(side=tk.LEFT, padx=5)
        
        refresh_btn = tk.Button(button_frame, text="⟳ REFRESH", bg="#f39c12", fg="white",
                               font=("Arial", 11, "bold"), command=lambda: self.load_var_list())
        refresh_btn.pack(side=tk.LEFT, padx=5)
        
        # Load VAR list
        self.load_var_list()
        
        # Bind selection event
        self.var_listbox.bind('<<ListboxSelect>>', lambda e: self.on_var_select())
        
        # Close button
        close_btn = tk.Button(library_window, text="CLOSE", bg="#e74c3c", fg="white",
                             font=("Arial", 11, "bold"), command=library_window.destroy)
        close_btn.pack(pady=10)
    
    def load_video_list(self, listbox, preview_label, info_label):
        """Memuat daftar video dari folder (hanya file yang benar-benar ada)"""
        listbox.delete(0, tk.END)
        
        # Hapus filepaths attribute
        if hasattr(listbox, 'filepaths'):
            delattr(listbox, 'filepaths')
        
        # Ambil file video langsung dari folder
        video_files = self.get_video_files_from_folder(self.video_folder)
        
        if not video_files:
            listbox.insert(tk.END, "No recordings found")
            return
        
        # Buat list untuk menyimpan filepaths
        filepaths = []
        
        for filepath in video_files:
            # Parse info dari filename
            video_info = self.parse_video_filename(filepath)
            
            # Format tampilan
            display_text = f"{video_info['timestamp']} - {video_info['aka_name']} vs {video_info['ao_name']} ({video_info['aka_score']}-{video_info['ao_score']})"
            listbox.insert(tk.END, display_text)
            filepaths.append(filepath)
        
        # Simpan filepaths sebagai attribute listbox
        listbox.filepaths = filepaths
        
        # Update preview dan info jika kosong
        if preview_label and info_label:
            preview_label.config(image='', text="Select a video\nfrom the list")
            info_label.config(text="No video selected")
    
    def load_var_list(self):
        """Memuat daftar video VAR dari folder (hanya file yang benar-benar ada)"""
        self.var_listbox.delete(0, tk.END)
        
        # Hapus filepaths attribute
        if hasattr(self.var_listbox, 'filepaths'):
            delattr(self.var_listbox, 'filepaths')
        
        # Ambil file video VAR langsung dari folder
        var_files = self.get_video_files_from_folder(self.var_folder)
        
        if not var_files:
            self.var_listbox.insert(tk.END, "No VAR recordings found")
            return
        
        # Buat list untuk menyimpan filepaths
        filepaths = []
        
        for filepath in var_files:
            filename = os.path.basename(filepath)
            # Coba ekstrak nomor VAR dari filename
            var_num = 0
            if 'VAR_' in filename:
                parts = filename.split('_')
                if len(parts) >= 2 and parts[1].isdigit():
                    var_num = int(parts[1])
            
            # Parse info
            video_info = self.parse_video_filename(filepath)
            
            # Format tampilan untuk VAR
            display_text = f"VAR #{var_num:02d} - {video_info['timestamp']} - {video_info['aka_name']} vs {video_info['ao_name']}"
            self.var_listbox.insert(tk.END, display_text)
            filepaths.append(filepath)
        
        # Simpan filepaths sebagai attribute listbox
        self.var_listbox.filepaths = filepaths
        
        # Reset preview
        if hasattr(self, 'var_preview_label'):
            self.var_preview_label.config(image='', text="Select a VAR video\nfrom the list")
        if hasattr(self, 'var_info_label'):
            self.var_info_label.config(text="No video selected")
    
    def on_video_select(self, listbox, info_label, preview_label):
        """Handler ketika video dipilih dari listbox"""
        selection = listbox.curselection()
        if not selection:
            return
        
        index = selection[0]
        if hasattr(listbox, 'filepaths') and index < len(listbox.filepaths):
            filepath = listbox.filepaths[index]
            if os.path.exists(filepath):
                # Update info label
                file_size = self.get_file_size(filepath)
                mod_time = datetime.fromtimestamp(os.path.getmtime(filepath)).strftime('%Y-%m-%d %H:%M:%S')
                
                info_text = f"File: {os.path.basename(filepath)}\n"
                info_text += f"Location: {filepath}\n"
                info_text += f"Size: {file_size}\n"
                info_text += f"Modified: {mod_time}"
                info_label.config(text=info_text)
                
                # Try to show thumbnail/preview
                self.show_video_thumbnail(filepath, preview_label)
            else:
                info_label.config(text="File not found!")
                preview_label.config(image='', text="File not found")
    
    def on_var_select(self):
        """Handler ketika video VAR dipilih"""
        selection = self.var_listbox.curselection()
        if not selection:
            return
        
        index = selection[0]
        if hasattr(self.var_listbox, 'filepaths') and index < len(self.var_listbox.filepaths):
            filepath = self.var_listbox.filepaths[index]
            if os.path.exists(filepath):
                # Update info label
                file_size = self.get_file_size(filepath)
                mod_time = datetime.fromtimestamp(os.path.getmtime(filepath)).strftime('%Y-%m-%d %H:%M:%S')
                
                info_text = f"File: {os.path.basename(filepath)}\n"
                info_text += f"Location: {filepath}\n"
                info_text += f"Size: {file_size}\n"
                info_text += f"Modified: {mod_time}"
                self.var_info_label.config(text=info_text)
                
                # Try to show thumbnail/preview
                self.show_video_thumbnail(filepath, self.var_preview_label)
            else:
                self.var_info_label.config(text="File not found!")
                self.var_preview_label.config(image='', text="File not found")
    
    def show_video_thumbnail(self, filepath, preview_label):
        """Menampilkan thumbnail dari video"""
        try:
            cap = cv2.VideoCapture(filepath)
            ret, frame = cap.read()
            if ret:
                # Resize frame untuk preview
                frame_rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
                h, w = frame_rgb.shape[:2]
                max_size = 250
                if w > h:
                    new_w = max_size
                    new_h = int(h * (max_size / w))
                else:
                    new_h = max_size
                    new_w = int(w * (max_size / h))
                
                resized = cv2.resize(frame_rgb, (new_w, new_h))
                img = ImageTk.PhotoImage(Image.fromarray(resized))
                preview_label.config(image=img, text="")
                preview_label.image = img
            cap.release()
        except Exception as e:
            print(f"Error showing thumbnail: {e}")
            preview_label.config(image='', text="Preview not available")
    
    def get_file_size(self, filepath):
        """Mendapatkan ukuran file dalam format yang mudah dibaca"""
        size = os.path.getsize(filepath)
        for unit in ['B', 'KB', 'MB', 'GB']:
            if size < 1024.0:
                return f"{size:.1f} {unit}"
            size /= 1024.0
        return f"{size:.1f} GB"
    
    def play_selected_video(self):
        """Memutar video yang dipilih menggunakan player default OS"""
        if hasattr(self, 'video_listbox') and self.video_listbox.curselection():
            index = self.video_listbox.curselection()[0]
            if hasattr(self.video_listbox, 'filepaths') and index < len(self.video_listbox.filepaths):
                filepath = self.video_listbox.filepaths[index]
                self.play_video(filepath)
    
    def play_selected_var_video(self):
        """Memutar video VAR yang dipilih"""
        if hasattr(self, 'var_listbox') and self.var_listbox.curselection():
            index = self.var_listbox.curselection()[0]
            if hasattr(self.var_listbox, 'filepaths') and index < len(self.var_listbox.filepaths):
                filepath = self.var_listbox.filepaths[index]
                self.play_video(filepath)
    
    def play_video(self, filepath):
        """Memutar video menggunakan aplikasi default OS"""
        if os.path.exists(filepath):
            try:
                if os.name == 'nt':  # Windows
                    os.startfile(filepath)
                else:  # Linux/Mac
                    import subprocess
                    subprocess.run(['xdg-open', filepath])
            except Exception as e:
                messagebox.showerror("Error", f"Cannot play video:\n{str(e)}")
        else:
            messagebox.showerror("Error", "Video file not found!")
    
    def open_video_folder(self):
        """Membuka folder rekaman pertandingan"""
        if os.name == 'nt':
            os.startfile(self.video_folder)
        else:
            import subprocess
            subprocess.run(['xdg-open', self.video_folder])
    
    def open_var_folder(self):
        """Membuka folder rekaman VAR"""
        if os.name == 'nt':
            os.startfile(self.var_folder)
        else:
            import subprocess
            subprocess.run(['xdg-open', self.var_folder])
    
    # ==================== VAR DECISION ====================
    def toggle_var_message(self, decision):
        if self.display_window is None or not self.display_window.winfo_exists():
            self.show_display_window()
            self.root.update()
        if self.display_window is None or not self.display_window.winfo_exists():
            return
        if self.var_message_popup is not None and self.var_message_popup.winfo_exists() and self.var_current_decision == decision:
            self.var_message_popup.destroy()
            self.var_message_popup = None
            self.var_current_decision = None
            return
        if self.var_message_popup is not None and self.var_message_popup.winfo_exists():
            self.var_message_popup.destroy()
        popup = tk.Toplevel(self.display_window)
        popup.overrideredirect(True)
        popup.configure(bg="black")
        popup_width = 800
        popup_height = 500
        x = self.display_window.winfo_x() + (self.display_window.winfo_width() // 2) - (popup_width // 2)
        y = self.display_window.winfo_y() + (self.display_window.winfo_height() // 2) - (popup_height // 2)
        popup.geometry(f"{popup_width}x{popup_height}+{x}+{y}")
        
        # Warna background berdasarkan decision
        bg_color = "#2ecc71" if decision == "YES" else "#e74c3c"
        popup.configure(bg=bg_color)
        
        # Frame utama untuk mengatur layout
        main_frame = tk.Frame(popup, bg=bg_color)
        main_frame.pack(expand=True, fill=tk.BOTH)
        
        # Tulisan VAR di atas (besar)
        var_label = tk.Label(main_frame, text="VAR", font=("Arial", 120, "bold"), 
                            fg="white", bg=bg_color)
        var_label.pack(expand=True, pady=(50, 20))
        
        # Tulisan YES/NO di bawah (lebih besar)
        decision_label = tk.Label(main_frame, text=decision, font=("Arial", 140, "bold"), 
                                 fg="white", bg=bg_color)
        decision_label.pack(expand=True, pady=(0, 50))
        
        self.var_message_popup = popup
        self.var_current_decision = decision
        popup.lift()
        popup.focus_force()
        popup.protocol("WM_DELETE_WINDOW", lambda: self.close_var_popup())
    
    def close_var_popup(self):
        if self.var_message_popup and self.var_message_popup.winfo_exists():
            self.var_message_popup.destroy()
        self.var_message_popup = None
        self.var_current_decision = None
    
    # ==================== TIMER ====================
    def update_timer_display(self):
        total_seconds = int(self.remaining_time)
        minutes = total_seconds // 60
        seconds = total_seconds % 60
        centiseconds = int((self.remaining_time - total_seconds) * 100)
        self.timer_label.config(text=f"{minutes:02d}:{seconds:02d}:{centiseconds:02d}")
        
        # Atur warna berdasarkan status
        if self.time_up:
            color = "white"
        elif self.paused:
            color = "white"
        elif self.running:
            color = "#e74c3c" if self.remaining_time <= 15 else "#2ecc71"
        else:
            color = "white"
        self.timer_label.config(fg=color)
    
    def update_camera_timer_display(self):
        if self.camera_timer_label:
            total_seconds = int(self.remaining_time)
            minutes = total_seconds // 60
            seconds = total_seconds % 60
            centiseconds = int((self.remaining_time - total_seconds) * 100)
            self.camera_timer_label.config(text=f"{minutes:02d}:{seconds:02d}:{centiseconds:02d}")
            
            if self.time_up:
                color = "white"
            elif self.paused:
                color = "white"
            elif self.running:
                color = "#e74c3c" if self.remaining_time <= 15 else "#2ecc71"
            else:
                color = "white"
            self.camera_timer_label.config(fg=color, bg="black")
    
    def update_display_timer(self):
        if not (self.display_window and self.display_window.winfo_exists()):
            return
        total_seconds = int(self.remaining_time)
        minutes = total_seconds // 60
        seconds = total_seconds % 60
        centiseconds = int((self.remaining_time - total_seconds) * 100)
        self.display_timer_label.config(text=f"{minutes:02d}:{seconds:02d}:{centiseconds:02d}")
        
        if self.time_up:
            color = "white"
            self.display_status_label.config(text="TIME UP!", fg="#e74c3c")
        elif self.paused:
            color = "white"
            self.display_status_label.config(text="YAME", fg="#f39c12")
        elif self.running:
            color = "#e74c3c" if self.remaining_time <= 15 else "#2ecc71"
            self.display_status_label.config(text="HAJIME", fg="#2ecc71")
        else:
            color = "white"
            self.display_status_label.config(text="HAJIME", fg="white")
        self.display_timer_label.config(fg=color)
    
    def update_all_timer_displays(self):
        self.update_timer_display()
        self.update_camera_timer_display()
        if self.display_window and self.display_window.winfo_exists():
            self.update_display_timer()
    
    def set_match_time(self):
        try:
            minutes = int(self.minute_var.get())
            seconds = int(self.second_var.get())
            if minutes < 0 or minutes > 30 or seconds < 0 or seconds > 59 or (minutes == 0 and seconds == 0):
                raise ValueError
            self.match_time = minutes * 60 + seconds
            self.remaining_time = self.match_time
            self.update_all_timer_displays()
            self.current_time_label.config(text=f"({minutes:02d}:{seconds:02d})", fg="#2ecc71")
        except:
            messagebox.showerror("Error", "Masukkan waktu yang valid (0-30 menit, 0-59 detik, tidak boleh 0:0)")
    
    def set_match_time_from_camera(self):
        try:
            minutes = int(self.cam_minute_var.get())
            seconds = int(self.cam_second_var.get())
            self.minute_var.set(str(minutes))
            self.second_var.set(str(seconds))
            self.match_time = minutes * 60 + seconds
            self.remaining_time = self.match_time
            self.update_all_timer_displays()
            self.current_time_label.config(text=f"({minutes:02d}:{seconds:02d})", fg="#2ecc71")
        except:
            messagebox.showerror("Error", "Waktu tidak valid")
    
    def start_timer(self):
        if self.running:
            return
        self.running = True
        self.paused = False
        self.time_up = False
        self.start_time = time.time()
        self.remaining_time = self.match_time
        self.target_end_time = self.start_time + self.match_time
        self.status_label.config(text="HAJIME", fg="#2ecc71")
        self.start_button.config(state=tk.DISABLED)
        self.pause_button.config(state=tk.NORMAL)
        self.continue_button.config(state=tk.DISABLED)
        self.update_all_timer_displays()
        if self.camera_running and not self.recording:
            self.start_recording()
        self.start_timer_update()
        self.update_var_button_state()
        if self.display_window and self.display_window.winfo_exists():
            self.start_display_timer()
    
    def pause_timer(self):
        if self.running:
            self.running = False
            self.paused = True
            self.pause_remaining_time = max(0, self.target_end_time - time.time())
            self.remaining_time = self.pause_remaining_time
            self.status_label.config(text="YAME", fg="#f39c12")
            self.update_all_timer_displays()
            self.start_button.config(state=tk.DISABLED)
            self.pause_button.config(state=tk.DISABLED)
            self.continue_button.config(state=tk.NORMAL)
            if self.timer_update_id:
                self.root.after_cancel(self.timer_update_id)
                self.timer_update_id = None
            if self.display_update_id and self.display_window and self.display_window.winfo_exists():
                self.display_window.after_cancel(self.display_update_id)
                self.display_update_id = None
            self.update_var_button_state()
    
    def continue_timer(self):
        if not self.running and self.paused:
            if self.var_recording:
                self.stop_var_recording()
            self.running = True
            self.paused = False
            self.start_time = time.time() - (self.match_time - self.remaining_time)
            self.target_end_time = self.start_time + self.match_time
            self.status_label.config(text="HAJIME", fg="#2ecc71")
            self.update_all_timer_displays()
            self.start_button.config(state=tk.DISABLED)
            self.pause_button.config(state=tk.NORMAL)
            self.continue_button.config(state=tk.DISABLED)
            if self.camera_running and not self.recording:
                self.start_recording()
            self.start_timer_update()
            self.update_var_button_state()
            if self.display_window and self.display_window.winfo_exists():
                self.start_display_timer()
    
    def start_timer_update(self):
        if self.running:
            self.update_timer_loop()
    
    def update_timer_loop(self):
        if self.running:
            current_time = time.time()
            self.remaining_time = max(0, self.target_end_time - current_time)
            self.update_all_timer_displays()
            if self.remaining_time <= 0:
                self.time_up = True
                self.running = False
                self.status_label.config(text="TIME UP!", fg="#e74c3c")
                self.update_all_timer_displays()
                self.start_button.config(state=tk.NORMAL)
                self.pause_button.config(state=tk.DISABLED)
                self.continue_button.config(state=tk.DISABLED)
                if self.recording:
                    self.stop_recording()
                if self.var_recording:
                    self.stop_var_recording()
                if self.display_update_id and self.display_window and self.display_window.winfo_exists():
                    self.display_window.after_cancel(self.display_update_id)
                    self.display_update_id = None
                self.update_var_button_state()
                # Otomatis generate PDF hasil pertandingan begitu waktu habis
                self.auto_export_result_pdf()
                return
            self.timer_update_id = self.root.after(self.update_interval, self.update_timer_loop)
    
    def reset_match(self):
        self.running = False
        self.paused = False
        self.time_up = False
        self.remaining_time = self.match_time
        self.update_all_timer_displays()
        self.status_label.config(text="HAJIME", fg="white")
        if self.recording:
            self.stop_recording()
        if self.var_recording:
            self.stop_var_recording()
        if self.timer_update_id:
            self.root.after_cancel(self.timer_update_id)
            self.timer_update_id = None
        if self.display_update_id and self.display_window and self.display_window.winfo_exists():
            self.display_window.after_cancel(self.display_update_id)
            self.display_update_id = None
        self.start_button.config(state=tk.NORMAL)
        self.pause_button.config(state=tk.DISABLED)
        self.continue_button.config(state=tk.DISABLED)
        self.timer_label.config(bg="#2c3e50", fg="white")
        if self.display_window and self.display_window.winfo_exists():
            self.display_timer_label.config(bg="#000000", fg="white")
            self.display_status_label.config(text="HAJIME", fg="white")
        # Reset scores, senshu, judges, dan history
        self.aka_score = 0
        self.ao_score = 0
        self.aka_senshu = False
        self.ao_senshu = False
        self.aka_score_label.config(text="0")
        self.ao_score_label.config(text="0")
        self.aka_senshu_var.set("")
        self.ao_senshu_var.set("")
        if self.display_window and self.display_window.winfo_exists():
            self.display_aka_score_label.config(text="0")
            self.display_ao_score_label.config(text="0")
            self.display_aka_senshu_var.set("")
            self.display_ao_senshu_var.set("")
        # Reset history counters
        self.aka_history = {"Yuko": 0, "Waza-ari": 0, "Ippon": 0}
        self.ao_history = {"Yuko": 0, "Waza-ari": 0, "Ippon": 0}
        self.update_history_display()
        self.var_counter = 0
        self.reset_all_judges()
        self.update_var_button_state()
        self.close_var_popup()
        
        # ===== PERBAIKAN: Reset nama dan kontingen ke default =====
        self.reset_player_names()
    
    def reset_player_names(self):
        """Reset nama dan kontingen pemain ke nilai default"""
        # Reset AKA
        self.aka_name = self.default_aka_name
        self.aka_contingent = self.default_aka_contingent
        self.aka_name_var.set(self.aka_name)
        self.aka_contingent_var.set(self.aka_contingent)
        
        # Reset AO
        self.ao_name = self.default_ao_name
        self.ao_contingent = self.default_ao_contingent
        self.ao_name_var.set(self.ao_name)
        self.ao_contingent_var.set(self.ao_contingent)
        
        # Update display window jika ada
        if self.display_window and self.display_window.winfo_exists():
            self.display_aka_name_var.set(self.aka_name)
            self.display_aka_contingent_var.set(self.aka_contingent)
            self.display_ao_name_var.set(self.ao_name)
            self.display_ao_contingent_var.set(self.ao_contingent)
    
    # ==================== EXPORT PDF HASIL ====================
    def auto_export_result_pdf(self):
        """Dipanggil otomatis saat waktu pertandingan habis (TIME UP)."""
        try:
            filepath = self.export_result_pdf()
            messagebox.showinfo("PDF Hasil Tersimpan",
                                 f"Waktu selesai!\nHasil pertandingan otomatis disimpan ke:\n{filepath}")
        except Exception as e:
            messagebox.showerror("Gagal Membuat PDF", f"Terjadi kesalahan saat membuat PDF hasil:\n{e}")

    def manual_export_result_pdf(self):
        """Export PDF secara manual kapan saja lewat tombol EXPORT PDF."""
        try:
            filepath = self.export_result_pdf()
            messagebox.showinfo("PDF Hasil Tersimpan", f"Hasil pertandingan disimpan ke:\n{filepath}")
        except Exception as e:
            messagebox.showerror("Gagal Membuat PDF", f"Terjadi kesalahan saat membuat PDF hasil:\n{e}")

    def export_result_pdf(self, manual=False):
        """
        Membuat file PDF berisi hasil akhir pertandingan:
        - Skor AKA vs AO
        - Hasil Judges (CH1, CH2, CH3, HC, H) AKA vs AO
        - Hasil Senshu AKA vs AO
        - Hasil History poin (Yuko, Waza-ari, Ippon) AKA vs AO
        Nama file otomatis berdasarkan tanggal & waktu proses.
        Mengembalikan path file PDF yang dihasilkan.
        """
        now = datetime.now()
        timestamp_str = now.strftime("%Y%m%d_%H%M%S")
        tanggal_tampil = now.strftime("%d-%m-%Y %H:%M:%S")

        filename = f"Hasil_Kumite_{timestamp_str}.pdf"
        filepath = os.path.join(self.pdf_result_folder, filename)

        doc = SimpleDocTemplate(
            filepath, pagesize=A4,
            topMargin=1.5 * cm, bottomMargin=1.5 * cm,
            leftMargin=1.5 * cm, rightMargin=1.5 * cm
        )
        styles = getSampleStyleSheet()
        title_style = ParagraphStyle(
            "TitleCustom", parent=styles["Title"], alignment=TA_CENTER, fontSize=18
        )
        subtitle_style = ParagraphStyle(
            "SubtitleCustom", parent=styles["Normal"], alignment=TA_CENTER, fontSize=10, textColor=colors.grey
        )
        section_style = ParagraphStyle(
            "SectionHeader", parent=styles["Heading2"], fontSize=13,
            textColor=colors.white, backColor=colors.HexColor("#2c3e50"),
            spaceBefore=10, spaceAfter=6, leftIndent=6, borderPadding=6
        )

        story = []

        # ---------- Header ----------
        story.append(Paragraph("HASIL PERTANDINGAN KUMITE", title_style))
        story.append(Paragraph(f"Dicetak otomatis pada: {tanggal_tampil}", subtitle_style))
        story.append(Spacer(1, 14))

        # ---------- Info Atlet ----------
        info_data = [
            ["", "AKA (Merah)", "AO (Biru)"],
            ["Nama Atlet", self.aka_name, self.ao_name],
            ["Kontingen", self.aka_contingent, self.ao_contingent],
            ["Durasi Pertandingan", self._format_match_time(), self._format_match_time()],
        ]
        info_table = Table(info_data, colWidths=[4.5 * cm, 6 * cm, 6 * cm])
        info_table.setStyle(TableStyle([
            ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#34495e")),
            ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
            ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
            ("BACKGROUND", (1, 1), (1, -1), colors.HexColor("#fdecea")),
            ("BACKGROUND", (2, 1), (2, -1), colors.HexColor("#eaf2fd")),
            ("GRID", (0, 0), (-1, -1), 0.5, colors.grey),
            ("FONTNAME", (0, 1), (0, -1), "Helvetica-Bold"),
            ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
            ("ALIGN", (1, 0), (-1, -1), "CENTER"),
            ("FONTSIZE", (0, 0), (-1, -1), 10),
            ("TOPPADDING", (0, 0), (-1, -1), 6),
            ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
        ]))
        story.append(info_table)
        story.append(Spacer(1, 16))

        # ---------- 1. Skor Akhir ----------
        story.append(Paragraph("1. SKOR AKHIR", section_style))
        skor_data = [
            ["AKA (Merah)", "AO (Biru)"],
            [str(self.aka_score), str(self.ao_score)],
            ["SENSHU" if self.aka_senshu else "-", "SENSHU" if self.ao_senshu else "-"],
        ]
        skor_table = Table(skor_data, colWidths=[8 * cm, 8 * cm])
        skor_table.setStyle(TableStyle([
            ("BACKGROUND", (0, 0), (0, 0), colors.HexColor("#e74c3c")),
            ("BACKGROUND", (1, 0), (1, 0), colors.HexColor("#3498db")),
            ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
            ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
            ("FONTSIZE", (0, 1), (-1, 1), 24),
            ("FONTNAME", (0, 1), (-1, 1), "Helvetica-Bold"),
            ("FONTSIZE", (0, 2), (-1, 2), 11),
            ("TEXTCOLOR", (0, 2), (-1, 2), colors.HexColor("#e67e22")),
            ("FONTNAME", (0, 2), (-1, 2), "Helvetica-Bold"),
            ("GRID", (0, 0), (-1, -1), 0.5, colors.grey),
            ("ALIGN", (0, 0), (-1, -1), "CENTER"),
            ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
            ("TOPPADDING", (0, 0), (-1, -1), 8),
            ("BOTTOMPADDING", (0, 0), (-1, -1), 8),
        ]))
        story.append(skor_table)
        story.append(Spacer(1, 16))

        # ---------- 2. Hasil Judges ----------
        story.append(Paragraph("2. HASIL JUDGES (Hantei)", section_style))
        judge_positions = ["CH1", "CH2", "CH3", "HC", "H"]
        judges_data = [["Juri"] + judge_positions]
        judges_data.append(
            ["AKA"] + ["✔" if self.aka_judges[j] else "-" for j in judge_positions]
        )
        judges_data.append(
            ["AO"] + ["✔" if self.ao_judges[j] else "-" for j in judge_positions]
        )
        judges_table = Table(judges_data, colWidths=[3 * cm] + [2.6 * cm] * 5)
        judges_table.setStyle(TableStyle([
            ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#34495e")),
            ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
            ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
            ("BACKGROUND", (0, 1), (0, 1), colors.HexColor("#e74c3c")),
            ("BACKGROUND", (0, 2), (0, 2), colors.HexColor("#3498db")),
            ("TEXTCOLOR", (0, 1), (0, 2), colors.white),
            ("FONTNAME", (0, 1), (0, 2), "Helvetica-Bold"),
            ("GRID", (0, 0), (-1, -1), 0.5, colors.grey),
            ("ALIGN", (0, 0), (-1, -1), "CENTER"),
            ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
            ("TOPPADDING", (0, 0), (-1, -1), 6),
            ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
        ]))
        story.append(judges_table)
        story.append(Spacer(1, 16))

        # ---------- 3. Hasil Senshu ----------
        story.append(Paragraph("3. HASIL SENSHU", section_style))
        senshu_data = [
            ["AKA (Merah)", "AO (Biru)"],
            ["SENSHU" if self.aka_senshu else "TIDAK", "SENSHU" if self.ao_senshu else "TIDAK"],
        ]
        senshu_table = Table(senshu_data, colWidths=[8 * cm, 8 * cm])
        senshu_table.setStyle(TableStyle([
            ("BACKGROUND", (0, 0), (0, 0), colors.HexColor("#e74c3c")),
            ("BACKGROUND", (1, 0), (1, 0), colors.HexColor("#3498db")),
            ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
            ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
            ("FONTSIZE", (0, 1), (-1, 1), 12),
            ("FONTNAME", (0, 1), (-1, 1), "Helvetica-Bold"),
            ("GRID", (0, 0), (-1, -1), 0.5, colors.grey),
            ("ALIGN", (0, 0), (-1, -1), "CENTER"),
            ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
            ("TOPPADDING", (0, 0), (-1, -1), 8),
            ("BOTTOMPADDING", (0, 0), (-1, -1), 8),
        ]))
        story.append(senshu_table)
        story.append(Spacer(1, 16))

        # ---------- 4. Hasil History Poin ----------
        story.append(Paragraph("4. HASIL HISTORY POIN", section_style))
        history_data = [
            ["Jenis Poin", "AKA (Merah)", "AO (Biru)"],
            ["Yuko (1 poin)", str(self.aka_history["Yuko"]), str(self.ao_history["Yuko"])],
            ["Waza-ari (2 poin)", str(self.aka_history["Waza-ari"]), str(self.ao_history["Waza-ari"])],
            ["Ippon (3 poin)", str(self.aka_history["Ippon"]), str(self.ao_history["Ippon"])],
            ["TOTAL", str(self.aka_score), str(self.ao_score)],
        ]
        history_table = Table(history_data, colWidths=[5.5 * cm, 5.25 * cm, 5.25 * cm])
        history_table.setStyle(TableStyle([
            ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#34495e")),
            ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
            ("FONTNAME", (0, 0), (-1, 0), "Helvetica-Bold"),
            ("BACKGROUND", (0, -1), (-1, -1), colors.HexColor("#f1c40f")),
            ("FONTNAME", (0, -1), (-1, -1), "Helvetica-Bold"),
            ("GRID", (0, 0), (-1, -1), 0.5, colors.grey),
            ("ALIGN", (1, 0), (-1, -1), "CENTER"),
            ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
            ("TOPPADDING", (0, 0), (-1, -1), 6),
            ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
        ]))
        story.append(history_table)
        story.append(Spacer(1, 20))

        # ---------- Pemenang (opsional, indikatif) ----------
        if self.aka_score != self.ao_score:
            pemenang = "AKA (Merah)" if self.aka_score > self.ao_score else "AO (Biru)"
        elif self.aka_senshu != self.ao_senshu:
            pemenang = "AKA (Merah) - unggul Senshu" if self.aka_senshu else "AO (Biru) - unggul Senshu"
        else:
            pemenang = "SERI / Menunggu keputusan Hantei Juri"
        story.append(Paragraph(f"<b>Indikasi Unggul Sementara:</b> {pemenang}", styles["Normal"]))
        story.append(Spacer(1, 6))
        story.append(Paragraph(
            "<i>Catatan: Hasil akhir tetap mengikuti keputusan resmi wasit/juri di tatami.</i>",
            styles["Normal"]
        ))

        def draw_footer(canvas, document):
            canvas.saveState()
            canvas.setFont("Helvetica", 8)
            canvas.setFillColor(colors.grey)
            canvas.drawCentredString(A4[0] / 2, 0.8 * cm, COPYRIGHT_TEXT)
            canvas.restoreState()

        doc.build(story, onFirstPage=draw_footer, onLaterPages=draw_footer)
        return filepath

    def _format_match_time(self):
        minutes = self.match_time // 60
        seconds = self.match_time % 60
        return f"{minutes:02d}:{seconds:02d}"

    # ==================== SKOR & HISTORY ====================
    def adjust_score(self, player, points):
        if points > 0:
            if points == 1:
                self.update_history(player, "Yuko", 1)
            elif points == 2:
                self.update_history(player, "Waza-ari", 1)
            elif points == 3:
                self.update_history(player, "Ippon", 1)
        else:
            if points == -1:
                self.update_history(player, "Yuko", -1)
            elif points == -2:
                self.update_history(player, "Waza-ari", -1)
            elif points == -3:
                self.update_history(player, "Ippon", -1)
        
        if player == 'aka':
            self.aka_score = max(0, self.aka_score + points)
            self.aka_score_label.config(text=str(self.aka_score))
            if self.display_window and self.display_window.winfo_exists():
                self.display_aka_score_label.config(text=str(self.aka_score))
        else:
            self.ao_score = max(0, self.ao_score + points)
            self.ao_score_label.config(text=str(self.ao_score))
            if self.display_window and self.display_window.winfo_exists():
                self.display_ao_score_label.config(text=str(self.ao_score))
    
    def update_history(self, player, jenis, delta):
        if player == 'aka':
            new_val = self.aka_history[jenis] + delta
            if new_val >= 0:
                self.aka_history[jenis] = new_val
            self.aka_history_labels[jenis].config(text=str(self.aka_history[jenis]))
        else:
            new_val = self.ao_history[jenis] + delta
            if new_val >= 0:
                self.ao_history[jenis] = new_val
            self.ao_history_labels[jenis].config(text=str(self.ao_history[jenis]))
    
    def update_history_display(self):
        for jenis in ["Yuko", "Waza-ari", "Ippon"]:
            self.aka_history_labels[jenis].config(text=str(self.aka_history[jenis]))
            self.ao_history_labels[jenis].config(text=str(self.ao_history[jenis]))
    
    def toggle_senshu(self, player):
        if player == 'aka':
            self.aka_senshu = not self.aka_senshu
            self.aka_senshu_var.set("SENSHU" if self.aka_senshu else "")
            if self.display_window and self.display_window.winfo_exists():
                self.display_aka_senshu_var.set("SENSHU" if self.aka_senshu else "")
        else:
            self.ao_senshu = not self.ao_senshu
            self.ao_senshu_var.set("SENSHU" if self.ao_senshu else "")
            if self.display_window and self.display_window.winfo_exists():
                self.display_ao_senshu_var.set("SENSHU" if self.ao_senshu else "")
    
    def toggle_judge(self, player, judge):
        if player == 'aka':
            self.aka_judges[judge] = not self.aka_judges[judge]
            color = "yellow" if self.aka_judges[judge] else "white"
            bg = "#e67e22" if self.aka_judges[judge] else "#34495e"
            self.aka_judge_labels[judge].config(fg=color, bg=bg)
            if judge in self.display_aka_judge_labels:
                self.display_aka_judge_labels[judge].config(bg="#e74c3c" if self.aka_judges[judge] else "#7f8c8d")
        else:
            self.ao_judges[judge] = not self.ao_judges[judge]
            color = "yellow" if self.ao_judges[judge] else "white"
            bg = "#e67e22" if self.ao_judges[judge] else "#34495e"
            self.ao_judge_labels[judge].config(fg=color, bg=bg)
            if judge in self.display_ao_judge_labels:
                self.display_ao_judge_labels[judge].config(bg="#3498db" if self.ao_judges[judge] else "#7f8c8d")
    
    def reset_all_judges(self):
        for j in self.ao_judges:
            self.ao_judges[j] = False
            self.ao_judge_labels[j].config(fg="white", bg="#34495e")
            if j in self.display_ao_judge_labels:
                self.display_ao_judge_labels[j].config(bg="#7f8c8d")
        for j in self.aka_judges:
            self.aka_judges[j] = False
            self.aka_judge_labels[j].config(fg="white", bg="#34495e")
            if j in self.display_aka_judge_labels:
                self.display_aka_judge_labels[j].config(bg="#7f8c8d")
    
    def edit_player_info(self, player):
        edit_window = tk.Toplevel(self.root)
        edit_window.title(f"Edit Info {player.upper()}")
        edit_window.geometry("400x350")
        edit_window.configure(bg="#2c3e50")
        edit_window.transient(self.root)
        edit_window.grab_set()
        tk.Label(edit_window, text=f"EDIT INFO {player.upper()}", font=("Arial",16,"bold"), fg="white", bg="#34495e").pack(fill=tk.X, pady=10)
        frame = tk.Frame(edit_window, bg="#2c3e50")
        frame.pack(padx=20, pady=20)
        tk.Label(frame, text="Nama Atlet:", font=("Arial",12), fg="white", bg="#2c3e50").pack(anchor=tk.W)
        name_var = tk.StringVar(value=self.aka_name if player=='aka' else self.ao_name)
        name_entry = tk.Entry(frame, textvariable=name_var, font=("Arial",12), width=30)
        name_entry.pack(pady=5)
        tk.Label(frame, text="Kontingen:", font=("Arial",12), fg="white", bg="#2c3e50").pack(anchor=tk.W)
        cont_var = tk.StringVar(value=self.aka_contingent if player=='aka' else self.ao_contingent)
        cont_entry = tk.Entry(frame, textvariable=cont_var, font=("Arial",12), width=30)
        cont_entry.pack(pady=5)
        def save():
            new_name = name_var.get().strip()
            if new_name:
                if player == 'aka':
                    self.aka_name = new_name
                    self.aka_contingent = cont_var.get().strip() or "-"
                    self.aka_name_var.set(self.aka_name)
                    self.aka_contingent_var.set(self.aka_contingent)
                    if self.display_window and self.display_window.winfo_exists():
                        self.display_aka_name_var.set(self.aka_name)
                        self.display_aka_contingent_var.set(self.aka_contingent)
                else:
                    self.ao_name = new_name
                    self.ao_contingent = cont_var.get().strip() or "-"
                    self.ao_name_var.set(self.ao_name)
                    self.ao_contingent_var.set(self.ao_contingent)
                    if self.display_window and self.display_window.winfo_exists():
                        self.display_ao_name_var.set(self.ao_name)
                        self.display_ao_contingent_var.set(self.ao_contingent)
                edit_window.destroy()
            else:
                messagebox.showwarning("Peringatan", "Nama tidak boleh kosong")
        tk.Button(frame, text="SAVE", bg="#27ae60", fg="white", command=save).pack(side=tk.LEFT, padx=5, pady=10)
        tk.Button(frame, text="CANCEL", bg="#7f8c8d", fg="white", command=edit_window.destroy).pack(side=tk.LEFT, padx=5, pady=10)
    
    # ==================== KAMERA & PEREKAMAN ====================
    def start_camera(self):
        if not self.camera_running:
            try:
                self.camera = cv2.VideoCapture(0)
                self.camera.set(cv2.CAP_PROP_FRAME_WIDTH, 1280)
                self.camera.set(cv2.CAP_PROP_FRAME_HEIGHT, 720)
                self.camera.set(cv2.CAP_PROP_FPS, 30)
                if not self.camera.isOpened():
                    messagebox.showerror("Error", "Tidak dapat membuka kamera")
                    return
                self.camera_running = True
                self.camera_status_label.config(text="● Kamera aktif", fg="#2ecc71")
                self.update_camera_timer_display()
                self.start_camera_update()
                self.update_var_button_state()
            except Exception as e:
                messagebox.showerror("Error", f"Gagal membuka kamera:\n{str(e)}")
    
    def start_camera_update(self):
        if self.camera_running:
            self.update_camera_frame()
    
    def update_camera_frame(self):
        if self.camera_running and self.camera:
            try:
                ret, frame = self.camera.read()
                if ret:
                    self.latest_frame = frame.copy()
                    if self.var_recording:
                        try:
                            frame_copy = self.latest_frame.copy()
                            self.var_recording_queue.put(frame_copy, timeout=0.05, block=False)
                        except queue.Full:
                            pass
                    frame_rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
                    h, w = frame_rgb.shape[:2]
                    max_h = self.camera_label.winfo_height()
                    max_w = self.camera_label.winfo_width()
                    if max_w > 1 and max_h > 1:
                        aspect = w / h
                        new_w = min(max_w, int(max_h * aspect))
                        new_h = min(max_h, int(max_w / aspect))
                        if new_w > 0 and new_h > 0:
                            resized = cv2.resize(frame_rgb, (new_w, new_h))
                            self.current_frame = ImageTk.PhotoImage(Image.fromarray(resized))
                            self.camera_label.config(image=self.current_frame)
                if self.camera_running:
                    self.update_camera_timer_display()
                    self.camera_update_id = self.root.after(33, self.update_camera_frame)
            except Exception as e:
                print(f"Camera error: {e}")
                self.stop_camera()
    
    def stop_camera(self):
        self.camera_running = False
        if self.recording:
            self.stop_recording()
        if self.var_recording:
            self.stop_var_recording()
        if self.camera:
            self.camera.release()
            self.camera = None
        if self.camera_update_id:
            self.root.after_cancel(self.camera_update_id)
            self.camera_update_id = None
        self.camera_status_label.config(text="● Kamera tidak aktif", fg="#e74c3c")
        self.camera_label.config(image='')
        self.update_var_button_state()
    
    def add_comprehensive_overlay(self, frame):
        try:
            h, w = frame.shape[:2]
            font = cv2.FONT_HERSHEY_DUPLEX
            cv2.rectangle(frame, (0,0), (w, int(h*0.12)), (0,0,0), -1)
            total_sec = int(self.remaining_time)
            mins = total_sec // 60
            secs = total_sec % 60
            centi = int((self.remaining_time - total_sec)*100)
            timer_text = f"{mins:02d}:{secs:02d}:{centi:02d}"
            cv2.putText(frame, timer_text, (20, int(h*0.08)), font, 1, (255,255,255), 2)
            cv2.putText(frame, f"AKA: {self.aka_score}", (w-200, int(h*0.08)), font, 0.8, (0,0,255), 2)
            cv2.putText(frame, f"AO: {self.ao_score}", (w-100, int(h*0.08)), font, 0.8, (255,0,0), 2)
            return frame
        except:
            return frame
    
    def start_recording(self):
        if not self.camera_running:
            messagebox.showwarning("Peringatan", "Start kamera terlebih dahulu!")
            return
        if self.recording:
            return
        try:
            timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
            filename = f"match_{timestamp}_{self.aka_name}_vs_{self.ao_name}.mp4"
            filepath = os.path.join(self.video_folder, filename)
            w = int(self.camera.get(cv2.CAP_PROP_FRAME_WIDTH))
            h = int(self.camera.get(cv2.CAP_PROP_FRAME_HEIGHT))
            fourcc = cv2.VideoWriter_fourcc(*'mp4v')
            self.video_writer = cv2.VideoWriter(filepath, fourcc, self.recording_fps, (w, h))
            if not self.video_writer.isOpened():
                raise Exception("Tidak dapat membuat file video")
            self.recording = True
            self.record_start_time = time.time()
            self.recording_status_label.config(text="● Perekaman: Aktif", fg="#2ecc71")
            while not self.recording_queue.empty():
                try: self.recording_queue.get_nowait()
                except: pass
            self.recording_thread = threading.Thread(target=self.recording_worker, daemon=True)
            self.recording_thread.start()
            self.frame_capture_thread = threading.Thread(target=self.capture_frames_for_recording, daemon=True)
            self.frame_capture_thread.start()
            self.current_video_file = filepath
            self.current_video_timestamp = timestamp
        except Exception as e:
            messagebox.showerror("Error", f"Gagal memulai perekaman:\n{str(e)}")
            self.recording = False
    
    def recording_worker(self):
        while self.recording:
            try:
                frame = self.recording_queue.get(timeout=1.0)
                if frame is None: break
                frame_with_overlay = self.add_comprehensive_overlay(frame)
                if self.video_writer:
                    self.video_writer.write(frame_with_overlay)
                self.recording_queue.task_done()
            except queue.Empty:
                continue
            except Exception as e:
                print(f"Recording error: {e}")
                break
    
    def capture_frames_for_recording(self):
        last_cap = 0
        while self.recording and self.camera_running:
            now = time.time()
            if now - last_cap >= self.frame_interval:
                if self.latest_frame is not None:
                    try:
                        self.recording_queue.put(self.latest_frame.copy(), timeout=0.05, block=False)
                        last_cap = now
                    except queue.Full:
                        pass
                else:
                    time.sleep(0.01)
            else:
                time.sleep(0.005)
    
    def stop_recording(self):
        if self.recording:
            self.recording = False
            time.sleep(0.1)
            try: self.recording_queue.put(None, timeout=0.5)
            except: pass
            if self.recording_thread: self.recording_thread.join(timeout=2.0)
            if self.frame_capture_thread: self.frame_capture_thread.join(timeout=2.0)
            if self.video_writer:
                self.video_writer.release()
                self.video_writer = None
            self.recording_status_label.config(text="● Perekaman: Tidak Aktif", fg="#e74c3c")
            if hasattr(self, 'current_video_file'):
                self.save_video_metadata()
                self.current_video_file = None
    
    def save_video_metadata(self):
        try:
            with open(self.metadata_file, 'r') as f:
                metadata = json.load(f)
        except:
            metadata = []
        
        # Cek apakah file sudah ada di metadata
        file_exists = False
        for item in metadata:
            if item.get('filepath') == self.current_video_file:
                file_exists = True
                break
        
        if not file_exists:
            video_info = {
                "filepath": self.current_video_file,
                "filename": os.path.basename(self.current_video_file),
                "timestamp": self.current_video_timestamp,
                "aka_name": self.aka_name,
                "ao_name": self.ao_name,
                "aka_score": self.aka_score,
                "ao_score": self.ao_score,
                "saved_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            }
            metadata.append(video_info)
            with open(self.metadata_file, 'w') as f:
                json.dump(metadata, f, indent=2)
    
    # ==================== VAR ====================
    def update_var_button_state(self):
        if not self.camera_running:
            self.var_button.config(state=tk.DISABLED, bg="#7f8c8d", text="VAR")
        elif self.var_recording:
            self.var_button.config(state=tk.NORMAL, bg="#e67e22", text="● VAR REC")
        elif self.paused:
            self.var_button.config(state=tk.NORMAL, bg="#27ae60", text="VAR READY")
        else:
            self.var_button.config(state=tk.DISABLED, bg="#7f8c8d", text="VAR")
    
    def trigger_var(self):
        if not self.camera_running:
            messagebox.showwarning("Peringatan", "Kamera tidak aktif!")
            return
        if not self.paused:
            messagebox.showwarning("Peringatan", "VAR hanya dapat digunakan saat pertandingan di-PAUSE!")
            return
        if self.var_recording:
            if messagebox.askyesno("VAR", "VAR sedang merekam. Hentikan dan mulai baru?"):
                self.stop_var_recording()
                self.start_var_recording()
            return
        if messagebox.askyesno("VAR", f"Rekam segmen VAR ke-{self.var_counter+1}?"):
            self.start_var_recording()
    
    def start_var_recording(self):
        try:
            if self.recording:
                self.stop_recording()
            self.var_counter += 1
            timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
            filename = f"VAR_{self.var_counter:02d}_{timestamp}_{self.aka_name}_vs_{self.ao_name}.mp4"
            filepath = os.path.join(self.var_folder, filename)
            w = int(self.camera.get(cv2.CAP_PROP_FRAME_WIDTH))
            h = int(self.camera.get(cv2.CAP_PROP_FRAME_HEIGHT))
            fourcc = cv2.VideoWriter_fourcc(*'mp4v')
            self.var_video_writer = cv2.VideoWriter(filepath, fourcc, self.recording_fps, (w, h))
            if not self.var_video_writer.isOpened():
                raise Exception("Tidak dapat membuat file VAR")
            self.var_recording = True
            self.var_record_start_time = time.time()
            self.var_status_label.config(text=f"● VAR: Merekam #{self.var_counter}", fg="#e67e22")
            while not self.var_recording_queue.empty():
                try: self.var_recording_queue.get_nowait()
                except: pass
            self.var_recording_thread = threading.Thread(target=self.var_recording_worker, daemon=True)
            self.var_recording_thread.start()
            self.current_video_segment = {"filepath": filepath, "var_number": self.var_counter, "timestamp": timestamp,
                                          "aka_name": self.aka_name, "ao_name": self.ao_name, "aka_score": self.aka_score, "ao_score": self.ao_score}
            if self.var_auto_stop_id:
                self.root.after_cancel(self.var_auto_stop_id)
            self.var_auto_stop_id = self.root.after(30000, self.check_and_stop_var_recording)
            self.update_var_button_state()
        except Exception as e:
            messagebox.showerror("Error", f"Gagal memulai VAR:\n{str(e)}")
            self.var_recording = False
            self.update_var_button_state()
    
    def var_recording_worker(self):
        while self.var_recording:
            try:
                frame = self.var_recording_queue.get(timeout=1.0)
                if frame is None: break
                frame_with_overlay = self.add_comprehensive_overlay(frame)
                if self.var_video_writer:
                    self.var_video_writer.write(frame_with_overlay)
                self.var_recording_queue.task_done()
            except queue.Empty:
                if self.latest_frame is not None:
                    try:
                        self.var_recording_queue.put(self.latest_frame.copy(), timeout=0.05, block=False)
                    except: pass
                continue
            except Exception as e:
                print(f"VAR error: {e}")
                break
    
    def check_and_stop_var_recording(self):
        if self.var_recording:
            if self.paused:
                self.var_auto_stop_id = self.root.after(30000, self.check_and_stop_var_recording)
            else:
                self.stop_var_recording()
    
    def stop_var_recording(self):
        if self.var_recording:
            self.var_recording = False
            if self.var_auto_stop_id:
                self.root.after_cancel(self.var_auto_stop_id)
                self.var_auto_stop_id = None
            try: self.var_recording_queue.put(None, timeout=0.5)
            except: pass
            if self.var_recording_thread:
                self.var_recording_thread.join(timeout=2.0)
            if self.var_video_writer:
                self.var_video_writer.release()
                self.var_video_writer = None
            self.var_status_label.config(text="● VAR: Tidak Aktif", fg="#7f8c8d")
            if self.current_video_segment:
                self.current_video_segment["duration"] = time.time() - self.var_record_start_time
                self.save_var_metadata(self.current_video_segment)
                self.current_video_segment = None
            self.update_var_button_state()
            if self.running and not self.recording:
                self.start_recording()
    
    def save_var_metadata(self, video_info):
        try:
            with open(self.var_metadata_file, 'r') as f:
                metadata = json.load(f)
        except:
            metadata = []
        
        # Cek apakah file sudah ada di metadata
        file_exists = False
        for item in metadata:
            if item.get('filepath') == video_info.get('filepath'):
                file_exists = True
                break
        
        if not file_exists:
            video_info["saved_at"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            metadata.append(video_info)
            with open(self.var_metadata_file, 'w') as f:
                json.dump(metadata, f, indent=2)
    
    # ==================== DISPLAY WINDOW ====================
    def show_display_window(self):
        if self.display_window is None or not self.display_window.winfo_exists():
            self.display_window = tk.Toplevel(self.root)
            self.display_window.title("KUMITE DISPLAY - Penonton")
            self.display_window.configure(bg="#000000")
            
            second_monitor = self.get_second_monitor()
            
            if second_monitor:
                x = second_monitor.x
                y = second_monitor.y
                width = second_monitor.width
                height = second_monitor.height
                self.display_window.geometry(f"{width}x{height}+{x}+{y}")
                print(f"Display window muncul di monitor kedua: {width}x{height}+{x}+{y}")
            else:
                screen_w = self.display_window.winfo_screenwidth()
                screen_h = self.display_window.winfo_screenheight()
                self.display_window.geometry(f"{int(screen_w*0.9)}x{int(screen_h*0.85)}+50+50")
                print("Display window muncul di monitor utama (hanya 1 monitor terdeteksi)")
            
            self.display_window.resizable(True, True)
            self.setup_display_window()
            self.display_window.bind("<Configure>", self.on_display_resize)
            
            self.close_var_popup()
        else:
            self.display_window.lift()
    
    def setup_display_window(self):
        for w in self.display_window.winfo_children():
            w.destroy()
        self.create_footer(self.display_window, "#1a1a1a", 14)
        main_container = tk.Frame(self.display_window, bg="#000000")
        main_container.pack(fill=tk.BOTH, expand=True, padx=20, pady=20)
        control_frame = tk.Frame(main_container, bg="#000000")
        control_frame.pack(fill=tk.X, pady=(0,20))
        tk.Button(control_frame, text="TOGGLE FULL SCREEN", font=("Arial",12,"bold"), bg="#9b59b6", fg="white", command=self.toggle_display_fullscreen).pack(side=tk.LEFT)
        tk.Button(control_frame, text="CLOSE DISPLAY", font=("Arial",12,"bold"), bg="#e74c3c", fg="white", command=self.close_display_window).pack(side=tk.RIGHT)
        header_frame = tk.Frame(main_container, bg="#000000")
        header_frame.pack(fill=tk.X, pady=(0,20))
        self.display_title_label = tk.Label(header_frame, text="KUMITE TOURNAMENT", font=("Arial",36,"bold"), fg="white", bg="#000000")
        self.display_title_label.pack(side=tk.LEFT)
        self.display_status_label = tk.Label(header_frame, text="HAJIME", font=("Arial",32,"bold"), fg="#2ecc71", bg="#000000")
        self.display_status_label.pack(side=tk.RIGHT)
        timer_frame = tk.Frame(main_container, bg="#000000")
        timer_frame.pack(fill=tk.X, pady=(0,30))
        self.display_timer_label = tk.Label(timer_frame, text="04:00:00", font=("Arial",96,"bold"), fg="white", bg="#000000")
        self.display_timer_label.pack(expand=True)
        score_panels_frame = tk.Frame(main_container, bg="#000000")
        score_panels_frame.pack(fill=tk.BOTH, expand=True, pady=(0,30))
        score_panels_frame.grid_columnconfigure(0, weight=1)
        score_panels_frame.grid_columnconfigure(1, weight=1)
        score_panels_frame.grid_rowconfigure(0, weight=1)
        # AO Panel
        ao_display_frame = tk.Frame(score_panels_frame, bg="#3498db", relief=tk.RAISED, bd=5)
        ao_display_frame.grid(row=0, column=0, sticky="nsew", padx=(0,10))
        ao_display_frame.grid_rowconfigure(0, weight=0)
        ao_display_frame.grid_rowconfigure(1, weight=2)
        ao_display_frame.grid_rowconfigure(2, weight=0)
        ao_display_frame.grid_columnconfigure(0, weight=1)
        ao_display_header = tk.Frame(ao_display_frame, bg="#2980b9", height=120)
        ao_display_header.grid(row=0, column=0, sticky="ew")
        ao_display_header.grid_propagate(False)
        self.display_ao_name_var = tk.StringVar(value=self.ao_name)
        self.display_ao_name_label = tk.Label(ao_display_header, textvariable=self.display_ao_name_var, font=("Arial",28,"bold"), fg="white", bg="#2980b9")
        self.display_ao_name_label.pack(expand=True, pady=(10,0))
        self.display_ao_contingent_var = tk.StringVar(value=self.ao_contingent)
        self.display_ao_contingent_label = tk.Label(ao_display_header, textvariable=self.display_ao_contingent_var, font=("Arial",22), fg="white", bg="#2980b9")
        self.display_ao_contingent_label.pack(expand=True, pady=(0,10))
        ao_score_display = tk.Frame(ao_display_frame, bg="#3498db")
        ao_score_display.grid(row=1, column=0, sticky="nsew")
        self.display_ao_score_label = tk.Label(ao_score_display, text="0", font=("Arial",180,"bold"), fg="white", bg="#3498db")
        self.display_ao_score_label.pack(expand=True)
        self.display_ao_senshu_var = tk.StringVar(value="")
        self.display_ao_senshu_label = tk.Label(ao_display_frame, textvariable=self.display_ao_senshu_var, font=("Arial",36,"bold"), fg="yellow", bg="#3498db")
        self.display_ao_senshu_label.grid(row=2, column=0, pady=15)
        # AKA Panel
        aka_display_frame = tk.Frame(score_panels_frame, bg="#e74c3c", relief=tk.RAISED, bd=5)
        aka_display_frame.grid(row=0, column=1, sticky="nsew", padx=(10,0))
        aka_display_frame.grid_rowconfigure(0, weight=0)
        aka_display_frame.grid_rowconfigure(1, weight=2)
        aka_display_frame.grid_rowconfigure(2, weight=0)
        aka_display_frame.grid_columnconfigure(0, weight=1)
        aka_display_header = tk.Frame(aka_display_frame, bg="#c0392b", height=120)
        aka_display_header.grid(row=0, column=0, sticky="ew")
        aka_display_header.grid_propagate(False)
        self.display_aka_name_var = tk.StringVar(value=self.aka_name)
        self.display_aka_name_label = tk.Label(aka_display_header, textvariable=self.display_aka_name_var, font=("Arial",28,"bold"), fg="white", bg="#c0392b")
        self.display_aka_name_label.pack(expand=True, pady=(10,0))
        self.display_aka_contingent_var = tk.StringVar(value=self.aka_contingent)
        self.display_aka_contingent_label = tk.Label(aka_display_header, textvariable=self.display_aka_contingent_var, font=("Arial",22), fg="white", bg="#c0392b")
        self.display_aka_contingent_label.pack(expand=True, pady=(0,10))
        aka_score_display = tk.Frame(aka_display_frame, bg="#e74c3c")
        aka_score_display.grid(row=1, column=0, sticky="nsew")
        self.display_aka_score_label = tk.Label(aka_score_display, text="0", font=("Arial",180,"bold"), fg="white", bg="#e74c3c")
        self.display_aka_score_label.pack(expand=True)
        self.display_aka_senshu_var = tk.StringVar(value="")
        self.display_aka_senshu_label = tk.Label(aka_display_frame, textvariable=self.display_aka_senshu_var, font=("Arial",36,"bold"), fg="yellow", bg="#e74c3c")
        self.display_aka_senshu_label.grid(row=2, column=0, pady=15)
        # Judges Display
        judges_display_frame = tk.Frame(main_container, bg="#000000")
        judges_display_frame.pack(fill=tk.X, pady=(0,10))
        ao_judges_display = tk.Frame(judges_display_frame, bg="#000000")
        ao_judges_display.pack(side=tk.LEFT, expand=True)
        tk.Label(ao_judges_display, text="AO Judges", font=("Arial",24,"bold"), fg="white", bg="#000000").pack(pady=(0,10))
        self.display_ao_judges_frame = tk.Frame(ao_judges_display, bg="#000000")
        self.display_ao_judges_frame.pack()
        aka_judges_display = tk.Frame(judges_display_frame, bg="#000000")
        aka_judges_display.pack(side=tk.RIGHT, expand=True)
        tk.Label(aka_judges_display, text="AKA Judges", font=("Arial",24,"bold"), fg="white", bg="#000000").pack(pady=(0,10))
        self.display_aka_judges_frame = tk.Frame(aka_judges_display, bg="#000000")
        self.display_aka_judges_frame.pack()
        self.create_judges_display_widgets()
        self.update_display_window()
        self.display_window.protocol("WM_DELETE_WINDOW", self.close_display_window)
    
    def create_judges_display_widgets(self):
        for w in self.display_ao_judges_frame.winfo_children(): w.destroy()
        for w in self.display_aka_judges_frame.winfo_children(): w.destroy()
        self.display_ao_judge_labels = {}
        self.display_aka_judge_labels = {}
        judge_positions = ["CH1","CH2","CH3","HC","H"]
        for j in judge_positions:
            bg = "#3498db" if self.ao_judges[j] else "#7f8c8d"
            label = tk.Label(self.display_ao_judges_frame, text=j, font=("Arial",20,"bold"), fg="white", bg=bg, width=6, height=2, relief=tk.RAISED, bd=3)
            label.pack(side=tk.LEFT, padx=5)
            self.display_ao_judge_labels[j] = label
        for j in judge_positions:
            bg = "#e74c3c" if self.aka_judges[j] else "#7f8c8d"
            label = tk.Label(self.display_aka_judges_frame, text=j, font=("Arial",20,"bold"), fg="white", bg=bg, width=6, height=2, relief=tk.RAISED, bd=3)
            label.pack(side=tk.LEFT, padx=5)
            self.display_aka_judge_labels[j] = label
    
    def on_display_resize(self, event):
        if event.widget == self.display_window:
            self.update_display_fonts()
    
    def update_display_fonts(self):
        if not (self.display_window and self.display_window.winfo_exists()): return
        w = self.display_window.winfo_width()
        h = self.display_window.winfo_height()
        if w>0 and h>0:
            min_dim = min(w,h)
            timer_fs = max(48, min(150, int(min_dim/15)))
            score_fs = max(180, min(400, int(min_dim/8)))
            name_fs = max(50, min(80, int(min_dim/20)))
            self.display_timer_label.config(font=("Arial", timer_fs, "bold"))
            self.display_ao_score_label.config(font=("Arial", score_fs, "bold"))
            self.display_aka_score_label.config(font=("Arial", score_fs, "bold"))
            self.display_ao_name_label.config(font=("Arial", name_fs, "bold"))
            self.display_aka_name_label.config(font=("Arial", name_fs, "bold"))
    
    def toggle_display_fullscreen(self):
        if self.display_window and self.display_window.winfo_exists():
            self.display_fullscreen = not self.display_fullscreen
            self.display_window.attributes('-fullscreen', self.display_fullscreen)
            if not self.display_fullscreen:
                second_monitor = self.get_second_monitor()
                if second_monitor:
                    x = second_monitor.x
                    y = second_monitor.y
                    width = second_monitor.width
                    height = second_monitor.height
                    self.display_window.geometry(f"{width}x{height}+{x}+{y}")
                else:
                    sw = self.display_window.winfo_screenwidth()
                    sh = self.display_window.winfo_screenheight()
                    self.display_window.geometry(f"{int(sw*0.9)}x{int(sh*0.85)}+50+50")
            self.update_display_fonts()
    
    def update_display_window(self):
        if not (self.display_window and self.display_window.winfo_exists()): return
        self.display_ao_score_label.config(text=str(self.ao_score))
        self.display_aka_score_label.config(text=str(self.aka_score))
        self.display_ao_name_var.set(self.ao_name)
        self.display_ao_contingent_var.set(self.ao_contingent)
        self.display_aka_name_var.set(self.aka_name)
        self.display_aka_contingent_var.set(self.aka_contingent)
        self.display_ao_senshu_var.set("SENSHU" if self.ao_senshu else "")
        self.display_aka_senshu_var.set("SENSHU" if self.aka_senshu else "")
        self.update_judges_display_colors()
    
    def update_judges_display_colors(self):
        for j in self.display_ao_judge_labels:
            self.display_ao_judge_labels[j].config(bg="#3498db" if self.ao_judges[j] else "#7f8c8d")
        for j in self.display_aka_judge_labels:
            self.display_aka_judge_labels[j].config(bg="#e74c3c" if self.aka_judges[j] else "#7f8c8d")
    
    def close_display_window(self):
        if self.display_window and self.display_window.winfo_exists():
            if self.display_update_id:
                self.display_window.after_cancel(self.display_update_id)
                self.display_update_id = None
            self.display_window.destroy()
        self.display_window = None
        self.display_fullscreen = False
        self.close_var_popup()
    
    def start_display_timer(self):
        if self.display_window and self.display_window.winfo_exists() and self.running:
            if self.display_update_id:
                self.display_window.after_cancel(self.display_update_id)
            self.update_display_timer_loop()
    
    def update_display_timer_loop(self):
        if not (self.display_window and self.display_window.winfo_exists()):
            return
        if self.running:
            self.update_display_timer()
            self.display_update_id = self.display_window.after(self.display_update_interval, self.update_display_timer_loop)
    
    def show_camera_fullscreen(self):
        if not self.camera_running:
            messagebox.showwarning("Peringatan", "Start kamera terlebih dahulu!")
            return
        if not self.camera_window or not self.camera_window.winfo_exists():
            self.camera_window = tk.Toplevel(self.root)
            self.camera_window.title("Live Camera - Fullscreen")
            self.camera_window.configure(bg="black")
            self.camera_window.attributes('-fullscreen', True)
            fs_frame = tk.Frame(self.camera_window, bg="black")
            fs_frame.pack(fill=tk.BOTH, expand=True)
            self.fullscreen_label = tk.Label(fs_frame, bg="black")
            self.fullscreen_label.pack(expand=True, fill=tk.BOTH)
            timer_frame = tk.Frame(fs_frame, bg="black")
            timer_frame.place(relx=0.5, rely=0.95, anchor="center")
            self.fullscreen_timer_label = tk.Label(timer_frame, text="04:00:00", font=("Arial",48,"bold"), fg="white", bg="black", padx=30, pady=15)
            self.fullscreen_timer_label.pack()
            exit_top = tk.Button(fs_frame, text="✖ EXIT", font=("Arial",16,"bold"), bg="#e74c3c", fg="white", bd=3, relief=tk.RAISED, command=self.exit_camera_fullscreen)
            exit_top.place(relx=1.0, x=-30, y=30, anchor="ne")
            exit_bottom = tk.Button(fs_frame, text="EXIT FULLSCREEN (ESC)", font=("Arial",14,"bold"), bg="#e74c3c", fg="white", command=self.exit_camera_fullscreen)
            exit_bottom.pack(side=tk.BOTTOM, pady=20)
            if self.recording:
                rec_label = tk.Label(fs_frame, text="● RECORDING", font=("Arial",18,"bold"), fg="#e74c3c", bg="black")
                rec_label.place(x=30, y=30)
            if self.var_recording:
                var_label = tk.Label(fs_frame, text=f"● VAR #{self.var_counter} RECORDING", font=("Arial",18,"bold"), fg="#e67e22", bg="black")
                var_label.place(x=30, y=80)
            self.camera_window.bind('<Escape>', lambda e: self.exit_camera_fullscreen())
            self.update_fullscreen_camera()
    
    def exit_camera_fullscreen(self):
        if self.camera_window and self.camera_window.winfo_exists():
            self.camera_window.destroy()
            self.camera_window = None
    
    def update_fullscreen_camera(self):
        if self.camera_window and self.camera_window.winfo_exists() and self.camera_running:
            if self.latest_frame is not None:
                frame_rgb = cv2.cvtColor(self.latest_frame, cv2.COLOR_BGR2RGB)
                w = self.camera_window.winfo_width()
                h = self.camera_window.winfo_height()
                if w > 1 and h > 1:
                    resized = cv2.resize(frame_rgb, (w, h))
                    img = ImageTk.PhotoImage(Image.fromarray(resized))
                    self.fullscreen_label.config(image=img)
                    self.fullscreen_label.image = img
                total_sec = int(self.remaining_time)
                mins = total_sec // 60
                secs = total_sec % 60
                centi = int((self.remaining_time - total_sec) * 100)
                self.fullscreen_timer_label.config(text=f"{mins:02d}:{secs:02d}:{centi:02d}")
                if self.time_up:
                    self.fullscreen_timer_label.config(fg="white")
                elif self.paused:
                    self.fullscreen_timer_label.config(fg="white")
                elif self.running:
                    self.fullscreen_timer_label.config(fg="#e74c3c" if self.remaining_time <= 15 else "#2ecc71")
                else:
                    self.fullscreen_timer_label.config(fg="white")
            self.camera_window.after(40, self.update_fullscreen_camera)

if __name__ == "__main__":
    root = tk.Tk()
    style = ttk.Style()
    style.theme_use('clam')
    app = JudoTimer(root)
    root.mainloop()